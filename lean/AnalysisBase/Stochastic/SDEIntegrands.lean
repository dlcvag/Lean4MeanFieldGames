/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.SDECoefficients

/-!
# The integrands of a stochastic differential equation

Groundwork for Øksendal's Theorem 5.2.1 (existence and uniqueness of solutions of SDEs). A
solution of `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` on `[0, T]` (`IsSDESolution`) asks that the
integrands `b_i(s, X_s)` and `σ_ij(s, X_s)` be those of an Itô process: jointly measurable and
adapted, with `∫_0^T |b_i(s, X_s)| ds < ∞` almost surely and `σ_ij(s, X_s)` in the class `W(0, T)`
of Definition 3.3.2. This file proves these conditions for coefficients of linear growth (5.2.1)
along a jointly measurable adapted process with `E ∫_0^T |X_t|² dt < ∞` (5.2.5).

## Main results

* `AnalysisBase.Stochastic.mem_itoClassW_comp_process_of_le`: a coefficient of linear growth along
  such a process is in `W(0, T)`.
* `AnalysisBase.Stochastic.ae_lintegral_enorm_lt_top_of_mem_itoClassW`: a process of `W(S, T)` has
  `∫_S^T |f| dt < ∞` almost surely.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-- **A coefficient of linear growth along a square integrable process is in `W(0, T)`**: if
`h(t, x)` is jointly measurable with `|h(t, x)| ≤ C(1 + |x|)` for `t ≤ T`, and `Y` is jointly
measurable and adapted to `ℱ` with `E[∫_0^T |Y_t|² dt] < ∞`, then `(t, ω) ↦ h(t, Y_t(ω))` is in
the class `W(0, T)` of Øksendal's Definition 3.3.2. -/
theorem mem_itoClassW_comp_process_of_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {C : ℝ} {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hh : Measurable (Function.uncurry h))
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hC : ∀ t ≤ T, ∀ x, |h t x| ≤ C * (1 + ‖x‖))
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) :
    (fun t ω ↦ h t (Y t ω)) ∈ itoClassW ℱ P 0 T :=
  mem_itoClassW_of_memLp (measurable_uncurry_comp_process hh hYm) (adapted_comp_process hh hYa)
    (memLp_comp_process_of_le hh hYm hC hY2)

/-- **A process of `W(S, T)` is integrable in time, almost surely**: if `f` is in the class
`W(S, T)` of Øksendal's Definition 3.3.2, then `∫_S^T |f(t, ω)| dt < ∞` for almost every `ω`,
since `|f| ≤ 1 + f²` and `[S, T]` has finite length. -/
theorem ae_lintegral_enorm_lt_top_of_mem_itoClassW {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P S T) :
    ∀ᵐ ω ∂P, ∫⁻ t, ‖f t ω‖ₑ ∂(timeVolume S T) < ∞ := by
  obtain ⟨-, -, hf⟩ := hf
  filter_upwards [hf] with ω hω
  have hle : ∀ t, ‖f t ω‖ₑ ≤ 1 + ENNReal.ofReal (f t ω ^ 2) := fun t ↦ by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (|f t ω| - 1 / 2), sq_abs (f t ω)]
  calc ∫⁻ t, ‖f t ω‖ₑ ∂(timeVolume S T)
      ≤ ∫⁻ t, (1 + ENNReal.ofReal (f t ω ^ 2)) ∂(timeVolume S T) := lintegral_mono hle
    _ = timeVolume S T Set.univ + ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) := by
        rw [lintegral_add_left measurable_const, lintegral_one]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, hω⟩

end AnalysisBase.Stochastic
