/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering
import AnalysisBase.Spec.Stochastic.LinearFilteringInnovation

/-!
# Challenge: the innovation process (Øksendal, Lemma 6.2.5 (i), (ii), (iv))

Target statements for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.5, in the
one-dimensional linear filtering problem (6.2.3), (6.2.4) (`IsLinearFilteringProblem`), for the
innovation process (6.2.12) `N_t = Z_t - ∫_0^t G(s) X̂_s ds` (`innovation`), where `X̂` is a jointly
measurable version of the estimate `X̂_s = P_{L(Z, s)}(X_s)` (`IsFilteringEstimate`).

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_isFilteringEstimate`: such a version
  exists.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_innovation`: `N_t ∈ L²(P)`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero`:
  (i), `N` has orthogonal increments, `E[(N_{t₁} - N_{s₁})(N_{t₂} - N_{s₂})] = 0` for
  non-overlapping intervals `[s₁, t₁]`, `[s₂, t₂]`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_sq`: (ii),
  `E[N_t²] = ∫_0^t D²(s) ds`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_le`: the inclusion
  `L(N, t) ⊆ L(Z, t)` of (iii), which the book calls clear. The equality is the challenge
  `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationSpace`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess_innovation`: (iv), `N` is a
  Gaussian process.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **A version of the estimate exists**: in the one-dimensional linear filtering problem there is
a jointly measurable `X̂(s, ω)` that represents the orthogonal projection `P_{L(Z, s)}(X_s)` of
`X_s` onto `L(Z, s)` for almost every time `s`, so the innovation process (6.2.12) is defined. -/
theorem IsLinearFilteringProblem.exists_isFilteringEstimate {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) :
    ∃ Xhat : ℝ≥0 → Ω → ℝ, IsFilteringEstimate X Z Xhat P := by
  sorry

/-- **The innovation process is square integrable**: in the one-dimensional linear filtering
problem, `N_t = Z_t - ∫_0^t G(s) X̂_s ds` is in `L²(P)` for every `t`. -/
theorem IsLinearFilteringProblem.memLp_innovation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    MemLp (innovation Z Xhat G t) 2 P := by
  sorry

/-- **The innovation process has orthogonal increments** (Øksendal, Lemma 6.2.5 (i)): in the
one-dimensional linear filtering problem, `E[(N_{t₁} - N_{s₁})(N_{t₂} - N_{s₂})] = 0` for
non-overlapping intervals `[s₁, t₁]` and `[s₂, t₂]`. -/
theorem IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {s₁ t₁ s₂ t₂ : ℝ≥0}
    (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hdisj : t₁ ≤ s₂ ∨ t₂ ≤ s₁) :
    ∫ ω, (innovation Z Xhat G t₁ ω - innovation Z Xhat G s₁ ω) *
      (innovation Z Xhat G t₂ ω - innovation Z Xhat G s₂ ω) ∂P = 0 := by
  sorry

/-- **The variance of the innovation process** (Øksendal, Lemma 6.2.5 (ii)): in the
one-dimensional linear filtering problem, `E[N_t²] = ∫_0^t D²(s) ds`. -/
theorem IsLinearFilteringProblem.integral_innovation_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    ∫ ω, innovation Z Xhat G t ω ^ 2 ∂P = ∫ s, D s ^ 2 ∂(timeVolume 0 t) := by
  sorry

/-- **The innovations span no more than the observations** (the inclusion of Øksendal,
Lemma 6.2.5 (iii) that the book calls clear): in the one-dimensional linear filtering problem,
`L(N, t) ⊆ L(Z, t)`. -/
theorem IsLinearFilteringProblem.linearClosedSpan_innovation_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    linearClosedSpan (innovation Z Xhat G) P t ≤ linearClosedSpan Z P t := by
  sorry

/-- **The innovation process is Gaussian** (Øksendal, Lemma 6.2.5 (iv)): in the one-dimensional
linear filtering problem, `N` is a Gaussian process. -/
theorem IsLinearFilteringProblem.isGaussianProcess_innovation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) :
    IsGaussianProcess (innovation Z Xhat G) P := by
  sorry

end AnalysisBase.Stochastic
