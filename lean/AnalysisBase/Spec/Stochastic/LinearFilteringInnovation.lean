/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-! # Specification: the closed linear spans, the estimate and the innovation process

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Section 6.2, solves the one-dimensional linear
filtering problem in five steps. They use three objects, defined here:

* `L(Y, t)`, for a process `Y`: the closure in `L²(P)` of the linear combinations
  `c₀ + c₁ Y_{s₁} + ⋯ + c_k Y_{s_k}` with `s_j ≤ t` (Step 1, p. 88; Step 2, p. 92). The book
  uses it for the observations `Z`, the innovation process `N` and the process `R` of Step 3;
* the estimate `X̂_s = P_{L(Z, s)}(X_s)` of Step 1, the orthogonal projection of `X_s` onto
  `L(Z, s)`, which is a class in `L²(P)` for each time `s`. The innovation process integrates it
  in time, so its statements take a jointly measurable version of it, a function `X̂(s, ω)` that
  is a representative of `P_{L(Z, s)}(X_s)` for almost every time `s` (`IsFilteringEstimate`);
* the innovation process (6.2.12), `N_t = Z_t - ∫_0^t G(s) X̂_s ds`, the integral taken path by
  path (`innovation`).

## Main definitions

* `AnalysisBase.Stochastic.linearClosedSpan`: `L(Y, t)`.
* `AnalysisBase.Stochastic.IsFilteringEstimate`: `X̂` is a jointly measurable version of
  `s ↦ P_{L(Z, s)}(X_s)`.
* `AnalysisBase.Stochastic.innovation`: the innovation process (6.2.12). -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **`L(Y, t)`** (Øksendal, Section 6.2, Steps 1 and 2): the topological closure in `L²(P)` of
the span of the classes almost everywhere equal to `1` or to some `Y_s`, `s ≤ t`. When every `Y_s`
is square integrable, as the book's observations are, this is the closure of the linear
combinations `c₀ + c₁ Y_{s₁} + ⋯ + c_k Y_{s_k}`, `s_j ≤ t`, `c_j ∈ ℝ`. Otherwise only the `Y_s`
in `L²(P)` are generators, and a square-integrable combination such as `Y_1 - Y_0` of two slices
that are not may be left out. -/
noncomputable def linearClosedSpan (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
    ∃ s ≤ t, (W : Ω → ℝ) =ᵐ[P] Y s}).topologicalClosure

/-- `L(Y, t)` is closed in the complete space `L²(P)`, so the orthogonal projection onto it is
defined. -/
noncomputable instance (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) :
    (linearClosedSpan Y P t).HasOrthogonalProjection := by
  unfold linearClosedSpan
  infer_instance

/-- **A version of the estimate `X̂_s = P_{L(Z, s)}(X_s)`** (Øksendal, Section 6.2, Step 1): `X̂` is
jointly measurable in `(s, ω)`, and for almost every time `s ≥ 0`, `X̂_s` is a representative of
the orthogonal projection in `L²(P)` of (the class of) `X_s` onto `L(Z, s)`. -/
structure IsFilteringEstimate (X Z Xhat : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- `(s, ω) ↦ X̂_s(ω)` is jointly measurable. -/
  measurable : Measurable (Function.uncurry Xhat)
  /-- For almost every time `s`, `X̂_s` represents `P_{L(Z, s)}(X_s)`. -/
  ae_eq_starProjection : ∀ T : ℝ≥0, ∀ᵐ s ∂(timeVolume 0 T), ∃ Y : Lp ℝ 2 P,
    (Y : Ω → ℝ) =ᵐ[P] X s ∧ ((linearClosedSpan Z P s).starProjection Y : Ω → ℝ) =ᵐ[P] Xhat s

/-- **The innovation process** (Øksendal (6.2.12)): `N_t = Z_t - ∫_0^t G(s) X̂_s ds`, the integral
taken path by path over `[0, t]`, where `X̂` is a version of the estimate `P_{L(Z, s)}(X_s)`
(`IsFilteringEstimate`). The integral is a Bochner integral, which is `0` at a path where
`s ↦ G(s) X̂_s(ω)` is not integrable on `[0, t]`; in the linear filtering problem it is integrable
for almost every path. -/
noncomputable def innovation (Z Xhat : ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Z t ω - ∫ s, G s * Xhat s ω ∂(timeVolume 0 t)

end AnalysisBase.Stochastic
