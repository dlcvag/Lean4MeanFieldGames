/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoIsometry

/-!
# Coefficients of linear growth along a process

Groundwork for Øksendal's Theorem 5.2.1 (existence and uniqueness of solutions of SDEs): the
coefficients `b(t, X_t)`, `σ(t, X_t)` of an SDE with linear growth (5.2.1) lie in `V(0, T)` when
`E ∫_0^T |X_t|² dt < ∞` (5.2.5). This file proves the regularity of `(t, ω) ↦ h(t, Y_t(ω))` for
a jointly measurable coefficient `h` and a process `Y` with values in `ℝⁿ`.

## Main results

* `AnalysisBase.Stochastic.measurable_uncurry_comp_process`: joint measurability of
  `(t, ω) ↦ h(t, Y_t(ω))`.
* `AnalysisBase.Stochastic.adapted_comp_process`: `t ↦ h(t, Y_t)` is adapted if `Y` is.
* `AnalysisBase.Stochastic.memLp_comp_process_of_le`: a coefficient of linear growth keeps a
  process with `E ∫_0^T |Y_t|² dt < ∞` in `L²(dt ⊗ P)` on `[0, T]`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-- If `h(t, x)` is jointly measurable and `Y` is jointly measurable, then
`(t, ω) ↦ h(t, Y_t(ω))` is jointly measurable. -/
theorem measurable_uncurry_comp_process {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hh : Measurable (Function.uncurry h))
    (hY : Measurable (Function.uncurry Y)) :
    Measurable (Function.uncurry fun t ω ↦ h t (Y t ω)) :=
  hh.comp (measurable_fst.prodMk hY)

/-- If `h(t, x)` is jointly measurable and `Y` is adapted to `ℱ`, then so is
`t ↦ h(t, Y_t)`. -/
theorem adapted_comp_process {ℱ : Filtration ℝ≥0 mΩ} {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hh : Measurable (Function.uncurry h))
    (hY : Adapted ℱ Y) : Adapted ℱ fun t ω ↦ h t (Y t ω) := fun t ↦
  (hh.comp (measurable_const.prodMk measurable_id) : Measurable (h t)).comp (hY t)

/-- **A coefficient of linear growth keeps a process in `L²`**: if `h(t, x)` is jointly
measurable with `|h(t, x)| ≤ C(1 + |x|)` for `t ≤ T`, and `Y` is jointly measurable with
`E[∫_0^T |Y_t|² dt] < ∞`, then `(t, ω) ↦ h(t, Y_t(ω))` is in `L²(dt ⊗ P)` on `[0, T]`. -/
theorem memLp_comp_process_of_le {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {C : ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hh : Measurable (Function.uncurry h)) (hY : Measurable (Function.uncurry Y))
    (hC : ∀ t ≤ T, ∀ x, |h t x| ≤ C * (1 + ‖x‖))
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) :
    MemLp (Function.uncurry fun t ω ↦ h t (Y t ω)) 2 ((timeVolume 0 T).prod P) := by
  have hmY : Measurable fun p : ℝ≥0 × Ω ↦ ‖Y p.1 p.2‖ := hY.norm
  have hYL : MemLp (fun p : ℝ≥0 × Ω ↦ ‖Y p.1 p.2‖) 2 ((timeVolume 0 T).prod P) := by
    refine memLp_iff.2 ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hmY.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have hm : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖Y p.1 p.2‖ₑ ^ 2) ((timeVolume 0 T).prod P) :=
      (hY.enorm.pow_const 2).aemeasurable
    have : ∫⁻ p, ‖‖Y p.1 p.2‖‖ₑ ^ (2 : ℝ≥0∞).toReal ∂((timeVolume 0 T).prod P)
        = ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P := by
      simp only [enorm_norm, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
      rw [lintegral_prod _ hm]
      exact lintegral_lintegral_swap hm
    rw [this]
    exact hY2.ne
  have hg : MemLp (fun p : ℝ≥0 × Ω ↦ |C| * (1 + ‖Y p.1 p.2‖)) 2
      ((timeVolume 0 T).prod P) :=
    (memLp_const (1 : ℝ)).add hYL |>.const_mul |C|
  refine hg.of_le (measurable_uncurry_comp_process hh hY).aestronglyMeasurable ?_
  have hae : ∀ᵐ t ∂(timeVolume 0 T), t ≤ T := by
    have : ∀ᵐ t ∂(timeVolume 0 T), t ∈ Set.Icc (0 : ℝ≥0) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [this] with t ht using ht.2
  have hae2 : ∀ᵐ p ∂((timeVolume 0 T).prod P), p.1 ≤ T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_fst measurable_const)).2
      (by filter_upwards [hae] with t ht using Filter.Eventually.of_forall fun _ ↦ ht)
  filter_upwards [hae2] with p hp
  simp only [Function.uncurry, Real.norm_eq_abs]
  calc |h p.1 (Y p.1 p.2)| ≤ C * (1 + ‖Y p.1 p.2‖) := hC _ hp _
    _ ≤ |C| * (1 + ‖Y p.1 p.2‖) := by
        gcongr; exact le_abs_self C
    _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖Y p.1 p.2‖), abs_abs]

end AnalysisBase.Stochastic
