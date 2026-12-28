/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim

/-! # Specification: the multidimensional linear filtering problem

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Section 6.3, studies the system and the
observations

* (6.3.1) `dX_t = F(t) X_t dt + C(t) dU_t`, with `F(t) ∈ ℝ^{n×n}`, `C(t) ∈ ℝ^{n×p}`,
* (6.3.2) `dZ_t = G(t) X_t dt + D(t) dV_t`, with `G(t) ∈ ℝ^{m×n}`, `D(t) ∈ ℝ^{m×r}`,

where `(U_t, V_t)` is a `(p + r)`-dimensional Brownian motion started at `0` (p. 86). The conditions
are those of the one-dimensional problem (p. 88): the coefficients are bounded on bounded
intervals, `Z_0 = 0`, and `X_0` is normally distributed and independent of `{U_t}` and `{V_t}`. The
condition on `D` is now that `D(t) D(t)ᵀ` is invertible for all `t` and that `(D(t) D(t)ᵀ)⁻¹` is
bounded on every bounded interval (p. 107).

`IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P` says this, for a filtration `ℱ`, as
`IsLinearFilteringProblem` does in one dimension:

* the vector `(U, V)`, written with `Fin.append`, is a `(p + r)`-dimensional Brownian motion for
  `ℱ` (`IsFilteredPreBrownianMotion`), so `U` and `V` are independent, and the Itô integrals
  against their coordinates are defined (Section 3.3). Almost every path of `U` and of `V` is
  continuous, as in the one-dimensional problem;
* `X` and `Z` are Itô processes (Section 4.2, `IsItoProcessMultidim`) against `U` and against `V`,
  which are jointly measurable, adapted to `ℱ` and have almost every path continuous, the book's
  convention that Itô integrals are `t`-continuous versions. Since `X` is adapted, `X_0` is
  `ℱ_0`-measurable, and so independent of `(U, V)`;
* `X_0` has a normal law on `ℝⁿ` (`HasGaussianLaw`, possibly degenerate, as in Appendix A), and
  `Z_0 = 0`;
* the entries of `F, C, G, D` are measurable, which the integrals need and the book leaves tacit,
  and bounded on bounded intervals;
* `D(t) D(t)ᵀ` is invertible for every `t`, and the entries of its inverse are bounded on bounded
  intervals.

The products of a matrix with the state are written as sums over coordinates.

## Main definitions

* `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim`: the system (6.3.1) and the
  observations (6.3.2) of the multidimensional linear filtering problem, with the book's
  conditions. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal Matrix

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The multidimensional linear filtering problem** (Øksendal, Section 6.3): the state
`X ∈ ℝⁿ` and the observations `Z ∈ ℝᵐ` satisfy the system (6.3.1)
`dX_t = F(t) X_t dt + C(t) dU_t` and the observations (6.3.2) `dZ_t = G(t) X_t dt + D(t) dV_t`,
`Z_0 = 0`, where `(U, V)` is a `(p + r)`-dimensional Brownian motion for the filtration `ℱ` with
almost surely continuous paths, `X_0` is normally distributed and `ℱ_0`-measurable (hence
independent of `U` and `V`), the matrices `F, C, G, D` are measurable and bounded on bounded
intervals, and `D(t) D(t)ᵀ` is invertible for every `t`, with inverse bounded on bounded
intervals. -/
structure IsLinearFilteringProblemMultidim {n m p r : ℕ} (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p))
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)) (F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ≥0 → Matrix (Fin n) (Fin p) ℝ) (G : ℝ≥0 → Matrix (Fin m) (Fin n) ℝ)
    (D : ℝ≥0 → Matrix (Fin m) (Fin r) ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop where
  /-- `(U, V)` is a `(p + r)`-dimensional Brownian motion for `ℱ`, started at `0`. -/
  brownian : IsFilteredPreBrownianMotion
    (fun t ω ↦ WithLp.toLp 2 (Fin.append (U t ω).ofLp (V t ω).ofLp)) ℱ P
  /-- Almost every path of `U` is continuous. -/
  ae_continuous_U : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω
  /-- Almost every path of `V` is continuous. -/
  ae_continuous_V : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω
  /-- The system (6.3.1): `dX_t = F(t) X_t dt + C(t) dU_t`. -/
  system : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j)
    U ℱ P
  /-- `(t, ω) ↦ X_t(ω)` is jointly measurable. -/
  measurable_state : Measurable (Function.uncurry X)
  /-- `X` is adapted to `ℱ`. -/
  adapted_state : Adapted ℱ X
  /-- Almost every path `t ↦ X_t(ω)` is continuous. -/
  ae_continuous_state : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω
  /-- The observations (6.3.2): `dZ_t = G(t) X_t dt + D(t) dV_t`. -/
  observation : IsItoProcessMultidim Z (fun k t ω ↦ ∑ j, G t k j * X t ω j)
    (fun k l t _ ↦ D t k l) V ℱ P
  /-- `(t, ω) ↦ Z_t(ω)` is jointly measurable. -/
  measurable_observation : Measurable (Function.uncurry Z)
  /-- `Z` is adapted to `ℱ`. -/
  adapted_observation : Adapted ℱ Z
  /-- Almost every path `t ↦ Z_t(ω)` is continuous. -/
  ae_continuous_observation : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω
  /-- `Z_0 = 0`. -/
  observation_zero : ∀ ω, Z 0 ω = 0
  /-- `X_0` is normally distributed. -/
  hasGaussianLaw_initial : HasGaussianLaw (X 0) P
  /-- The entries of `F` are measurable. -/
  measurable_F : ∀ i j, Measurable fun t ↦ F t i j
  /-- The entries of `C` are measurable. -/
  measurable_C : ∀ i j, Measurable fun t ↦ C t i j
  /-- The entries of `G` are measurable. -/
  measurable_G : ∀ k j, Measurable fun t ↦ G t k j
  /-- The entries of `D` are measurable. -/
  measurable_D : ∀ k l, Measurable fun t ↦ D t k l
  /-- `F, C, G, D` are bounded on bounded intervals. -/
  bounded : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ (∀ i j, |C t i j| ≤ M) ∧
    (∀ k j, |G t k j| ≤ M) ∧ ∀ k l, |D t k l| ≤ M
  /-- `D(t) D(t)ᵀ` is invertible for every `t`. -/
  isUnit_mul_transpose : ∀ t, IsUnit (D t * (D t)ᵀ)
  /-- `(D(t) D(t)ᵀ)⁻¹` is bounded on bounded intervals. -/
  bounded_inv : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ k l, |(D t * (D t)ᵀ)⁻¹ k l| ≤ M

end AnalysisBase.Stochastic
