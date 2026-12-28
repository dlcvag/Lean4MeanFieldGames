/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.SignedIntegral

/-! # Coordinate and strip helpers for traces on a planar rectangle

Shared helpers for `AnalysisBase.BoundedVariation.RectangleTrace` and
`AnalysisBase.BoundedVariation.RectangleTraceSlices`: integrability of a product with a bounded
factor, vanishing of the total variation of a finite signed measure on shrinking left strips
`Ioo a (a + h) ×ˢ Ioo c d`, the time reflection `(t, x) ↦ (-t, x)` used to pass from the side
`t = a` to the side `t = b`, and the coordinate swap `(t, x) ↦ (x, t)` used to pass to the spatial
sides, with their measure preservation.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.BoundedVariation.RectangleCoordinates

noncomputable section

/-- The product of an integrable function with an a.e. bounded, a.e. strongly measurable
function is integrable. -/
theorem integrableOn_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → ℝ} (hf : IntegrableOn f s μ)
    (hg : AEStronglyMeasurable g (μ.restrict s)) {C : ℝ}
    (hC : ∀ᵐ x ∂μ.restrict s, ‖g x‖ ≤ C) :
    IntegrableOn (fun x => f x * g x) s μ :=
  (hf.bdd_mul hg hC).congr (Eventually.of_forall fun _ => mul_comm _ _)

/-- The total variation of a finite signed measure on the left strip
`Ioo a (a + h) ×ˢ Ioo c d` tends to `0` as `h → 0⁺`. -/
theorem tendsto_variation_strip_left {a b c d : ℝ} (hab : a < b)
    (μ : SignedMeasure (ℝ × ℝ)) :
    Tendsto (fun h : ℝ => μ.variation.real (Ioo a (a + h) ×ˢ Ioo c d)) (𝓝[>] 0) (𝓝 0) := by
  let := isFiniteMeasure_variation_signed μ
  have hseq : Tendsto (fun n : ℕ => μ.variation (Ioo a (a + (b - a) / (n + 1 : ℝ)) ×ˢ Ioo c d))
      atTop (𝓝 0) := by
    have hempty : (⋂ n : ℕ, Ioo a (a + (b - a) / (n + 1 : ℝ)) ×ˢ Ioo c d) = ∅ := by
      ext ⟨t, x⟩
      simp only [mem_iInter, mem_prod, mem_Ioo, mem_empty_iff_false, iff_false, not_forall]
      by_cases hta : a < t
      · obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (t - a))
        refine ⟨N, fun h => ?_⟩
        have h1 : (b - a) / (N + 1 : ℝ) < t - a := by
          have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
          rw [div_lt_iff₀ hNpos]
          have h2 : (b - a) / (t - a) < (N + 1 : ℝ) := by linarith
          have h3 := (div_lt_iff₀ (sub_pos.mpr hta)).mp h2
          linarith
        linarith [h.1.2]
      · exact ⟨0, fun h => hta h.1.1⟩
    have hanti : Antitone (fun n : ℕ => Ioo a (a + (b - a) / (n + 1 : ℝ)) ×ˢ Ioo c d) := by
      intro m n hmn
      refine prod_mono (Ioo_subset_Ioo_right ?_) subset_rfl
      have h1 : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
      have h2 := div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity : (0 : ℝ) < m + 1) h1
      linarith
    have hconv := tendsto_measure_iInter_atTop
      (fun n => (isOpen_Ioo.prod isOpen_Ioo).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ.variation _⟩
    simpa [hempty, Function.comp_def] using hconv
  have hseq_real : Tendsto (fun n : ℕ => μ.variation.real
      (Ioo a (a + (b - a) / (n + 1 : ℝ)) ×ˢ Ioo c d)) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hseq
    simpa [Measure.real, Function.comp_def] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_real ε hε
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < N + 1))]
    with h hh
  have hle : μ.variation.real (Ioo a (a + h) ×ˢ Ioo c d) ≤
      μ.variation.real (Ioo a (a + (b - a) / (N + 1 : ℝ)) ×ˢ Ioo c d) :=
    measureReal_mono (prod_mono (Ioo_subset_Ioo_right (by linarith [hh.2])) subset_rfl)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN' ⊢
  exact lt_of_le_of_lt hle hN'

/-- The reflection `(t, x) ↦ (-t, x)` of the time coordinate. -/
def reflectT : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The reflection `(t, x) ↦ (-t, x)` as a measurable equivalence. -/
def reflectTMeas : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

theorem coe_reflectTMeas :
    (reflectTMeas : ℝ × ℝ → ℝ × ℝ) = (reflectT : ℝ × ℝ → ℝ × ℝ) := rfl

theorem reflectT_apply (z : ℝ × ℝ) : reflectT z = (-z.1, z.2) := rfl

/-- The time reflection preserves Lebesgue measure on `ℝ × ℝ`. -/
theorem measurePreserving_reflectT : MeasurePreserving reflectT volume volume := by
  change MeasurePreserving (Prod.map (fun t : ℝ => -t) id) volume volume
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)

/-- The coordinate swap `(t, x) ↦ (x, t)` as a continuous linear equivalence. -/
def swapCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

/-- The coordinate swap `(t, x) ↦ (x, t)` as a measurable equivalence. -/
def swapMeas : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodComm

/-- The coordinate swap preserves Lebesgue measure on `ℝ × ℝ`. -/
theorem measurePreserving_swapCLE : MeasurePreserving swapCLE volume volume := by
  change MeasurePreserving Prod.swap volume volume
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

end

end AnalysisBase.BoundedVariation.RectangleCoordinates
