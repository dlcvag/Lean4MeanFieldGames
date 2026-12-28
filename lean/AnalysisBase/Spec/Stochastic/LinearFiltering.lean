/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim

/-! # Specification: the one-dimensional linear filtering problem

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Section 6.2, studies the system and the
observations

* (6.2.3) `dX_t = F(t) X_t dt + C(t) dU_t`,
* (6.2.4) `dZ_t = G(t) X_t dt + D(t) dV_t`,

where `(U_t, V_t)` is a 2-dimensional Brownian motion started at `0`, and assumes (p. 88) that
`F, G, C, D` are bounded on bounded intervals, that `Z_0 = 0`, that `X_0` is normally distributed
and independent of `{U_t}` and `{V_t}`, and that `D(t)` is bounded away from `0` on bounded
intervals.

`IsLinearFilteringProblem X Z U V F C G D ℱ P` says this, for a filtration `ℱ`:

* `(U, V)` is a 2-dimensional Brownian motion for `ℱ` (`IsFilteredPreBrownianMotion`), so that the
  Itô integrals against `U` and `V` are defined (Section 3.3), and `U` and `V` are independent.
  Almost every path of `U` and of `V` is continuous, the book's continuous version of Brownian
  motion (p. 15, and ruling ST1 of `docs/STOCHASTIC_PLAN.md`): without it, a spike of `U` at a
  random time would change the given driver on almost every path and leave every law unchanged;
* `X` and `Z` are Itô processes (Definition 4.1.1) against `U` and against `V`, which are jointly
  measurable, adapted to `ℱ` and have almost every path continuous (`IsContinuousItoProcess`, the
  book's convention that Itô integrals are `t`-continuous versions). Since `X` is adapted, `X_0`
  is `ℱ_0`-measurable, and so independent of `(U, V)`;
* `X_0` has a normal law (`HasGaussianLaw`, possibly degenerate, as in Appendix A), and `Z_0 = 0`;
* `F, C, G, D` are measurable, which the integrals need and the book leaves tacit, bounded on
  bounded intervals, and `|D|` is bounded below by a positive constant on bounded intervals.

## Main definitions

* `AnalysisBase.Stochastic.IsLinearFilteringProblem`: the system (6.2.3) and the observations
  (6.2.4) of the one-dimensional linear filtering problem, with the book's conditions. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The one-dimensional linear filtering problem** (Øksendal, Section 6.2): the state `X` and
the observations `Z` satisfy the system (6.2.3) `dX_t = F(t) X_t dt + C(t) dU_t` and the
observations (6.2.4) `dZ_t = G(t) X_t dt + D(t) dV_t`, `Z_0 = 0`, where `(U, V)` is a
2-dimensional Brownian motion for the filtration `ℱ` with almost surely continuous paths, `X_0` is
normally distributed and `ℱ_0`-measurable (hence independent of `U` and `V`), the coefficients
`F, C, G, D` are measurable and bounded on bounded intervals, and `D` is bounded away from `0` on
bounded intervals. -/
structure IsLinearFilteringProblem (X Z U V : ℝ≥0 → Ω → ℝ) (F C G D : ℝ≥0 → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop where
  /-- `(U, V)` is a 2-dimensional Brownian motion for `ℱ`, started at `0`. -/
  brownian : IsFilteredPreBrownianMotion (fun t ω ↦ !₂[U t ω, V t ω]) ℱ P
  /-- Almost every path of `U` is continuous. -/
  ae_continuous_U : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω
  /-- Almost every path of `V` is continuous. -/
  ae_continuous_V : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω
  /-- The system (6.2.3): `dX_t = F(t) X_t dt + C(t) dU_t`, with `X` jointly measurable,
  adapted and with almost every path continuous. -/
  system : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) U ℱ P
  /-- The observations (6.2.4): `dZ_t = G(t) X_t dt + D(t) dV_t`, with `Z` jointly measurable,
  adapted and with almost every path continuous. -/
  observation : IsContinuousItoProcess Z (fun t ω ↦ G t * X t ω) (fun t _ ↦ D t) V ℱ P
  /-- `Z_0 = 0`. -/
  observation_zero : ∀ ω, Z 0 ω = 0
  /-- `X_0` is normally distributed. -/
  hasGaussianLaw_initial : HasGaussianLaw (X 0) P
  /-- `F` is measurable. -/
  measurable_F : Measurable F
  /-- `C` is measurable. -/
  measurable_C : Measurable C
  /-- `G` is measurable. -/
  measurable_G : Measurable G
  /-- `D` is measurable. -/
  measurable_D : Measurable D
  /-- `F, C, G, D` are bounded on bounded intervals. -/
  bounded : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, |F t| ≤ M ∧ |C t| ≤ M ∧ |G t| ≤ M ∧ |D t| ≤ M
  /-- `D` is bounded away from `0` on bounded intervals. -/
  bounded_away_D : ∀ T : ℝ≥0, ∃ δ > 0, ∀ t ≤ T, δ ≤ |D t|

end AnalysisBase.Stochastic
