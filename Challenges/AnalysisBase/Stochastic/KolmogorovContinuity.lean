/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Spec.Stochastic.BrownianMotion

/-!
# Challenge: Kolmogorov's continuity theorem

Target statements for `AnalysisBase.Stochastic.KolmogorovContinuity`, from Øksendal, *Stochastic
Differential Equations*, Theorem 2.2.3, p. 14, and the remark after (2.2.14), p. 15.

A process `X` with values in `ℝⁿ` satisfies Kolmogorov's condition (2.2.13) when for every `T > 0`
there are positive constants `α`, `β`, `D`, which may depend on `T`, with
`E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for `0 ≤ s, t ≤ T`. The expectation is the lower Lebesgue
integral, so a non-integrable increment doesn't satisfy the condition. A version of `X`
(Definition 2.2.2) is a process `Y` with `P(X_t = Y_t) = 1` for every `t`.

* `AnalysisBase.Stochastic.exists_continuous_version_real`: the real case.
* `AnalysisBase.Stochastic.exists_continuous_version`: Theorem 2.2.3, for `ℝⁿ`.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.exists_continuous_version`: Brownian motion has a
  continuous version, which is again a Brownian motion (p. 15).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Kolmogorov's continuity theorem, real case** (Øksendal, Theorem 2.2.3). Let `X` be a real
process with measurable values such that for every `T > 0` there are positive constants `α`, `β`,
`D` with `E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for `0 ≤ s, t ≤ T`. Then `X` has a continuous
version: a process `Y` with measurable values and every path continuous, such that `Y t = X t`
almost surely for every `t`. -/
theorem exists_continuous_version_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : ∀ T : ℝ≥0, 0 < T → ∃ α β D : ℝ, 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ α ∂P ≤ ENNReal.ofReal (D * |(t : ℝ) - s| ^ (1 + β))) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  sorry

/-- **Kolmogorov's continuity theorem** (Øksendal, Theorem 2.2.3). Let `X` be a process in `ℝⁿ`
with measurable values such that for every `T > 0` there are positive constants `α`, `β`, `D` with
`E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for `0 ≤ s, t ≤ T` (2.2.13). Then `X` has a continuous
version: a process `Y` with measurable values and every path continuous, such that `Y t = X t`
almost surely for every `t`. -/
theorem exists_continuous_version {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hXm : ∀ t, Measurable (X t))
    (hX : ∀ T : ℝ≥0, 0 < T → ∃ α β D : ℝ, 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ α ∂P ≤ ENNReal.ofReal (D * |(t : ℝ) - s| ^ (1 + β))) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ ∀ t, Y t =ᵐ[P] X t := by
  sorry

/-- **Brownian motion has a continuous version** (Øksendal, p. 15): an `n`-dimensional
pre-Brownian motion started at `x` with measurable values satisfies Kolmogorov's condition (2.2.13)
by (2.2.14), so it has a version `Y` with measurable values and every path continuous. That version
is a Brownian motion started at `x`. -/
theorem IsPreBrownianMotion.exists_continuous_version {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hB : IsPreBrownianMotion B x P)
    (hBm : ∀ t, Measurable (B t)) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ (∀ t, Y t =ᵐ[P] B t) ∧ IsBrownianMotion Y x P := by
  sorry

end AnalysisBase.Stochastic
