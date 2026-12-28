/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegral

/-!
# Minkowski's integral inequality in `eLpNorm` form (`1 ≤ p ≤ ∞`)

This module proves the `eLpNorm` companion to `AnalysisBase.Lp.lintegral_Lp_lintegral_le`,
covering all exponents `1 ≤ p ≤ ∞` (including the `p = ∞` essential-supremum endpoint) for jointly
measurable `[0, ∞]`-valued functions on `σ`-finite measure spaces.

## Main results

* `AnalysisBase.Lp.eLpNorm_lintegral_le`: for `1 ≤ p ≤ ∞` and `σ`-finite measures `μ` and `ν`,
  `eLpNorm (fun x => ∫⁻ y, F x y ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => F x y) p μ ∂ν`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnalysisBase.Lp

/-- For a jointly measurable function `F : α → β → ℝ≥0∞` and a `σ`-finite measure `μ`, the marginal
essential supremum `y ↦ essSup (fun x => F x y) μ` is measurable. -/
private lemma measurable_essSup_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun y => essSup (fun x => F x y) μ := by
  refine measurable_of_Iic fun c => ?_
  have h_eq : (fun y => essSup (fun x => F x y) μ) ⁻¹' Iic c =
      (fun y => μ ((Prod.mk · y) ⁻¹' {z : α × β | c < F z.1 z.2})) ⁻¹' {0} := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_singleton_iff]
    change essSup (fun x => F x y) μ ≤ c ↔ μ {x | c < F x y} = 0
    simp_rw [← not_le, ← ae_iff]
    constructor
    · intro hle
      filter_upwards [ENNReal.ae_le_essSup (fun x => F x y)] with x hx
      exact hx.trans hle
    · intro hae
      exact essSup_le_of_ae_le c hae
  rw [h_eq]
  exact (measurable_measure_prodMk_right (measurableSet_lt measurable_const hF))
    (measurableSet_singleton 0)

/-- Minkowski's integral inequality at `p = ∞` (`essSup` form): the essential supremum of a
marginal integral is at most the integral of the marginal essential suprema. -/
private lemma essSup_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    essSup (fun x => ∫⁻ y, F x y ∂ν) μ ≤ ∫⁻ y, essSup (fun x => F x y) μ ∂ν := by
  let g : β → ℝ≥0∞ := fun y => essSup (fun x => F x y) μ
  have hg : Measurable g := measurable_essSup_prod_right hF
  have hS : MeasurableSet {z : α × β | g z.2 < F z.1 z.2} :=
    measurableSet_lt (hg.comp measurable_snd) hF
  have hprod_zero : (μ.prod ν) {z : α × β | g z.2 < F z.1 z.2} = 0 := by
    rw [Measure.prod_apply_symm hS]
    have hsec : ∀ y, μ ((Prod.mk · y) ⁻¹' {z : α × β | g z.2 < F z.1 z.2}) = 0 := by
      intro y
      change μ {x | g y < F x y} = 0
      simp_rw [← not_le, ← ae_iff]
      exact ENNReal.ae_le_essSup (fun x => F x y)
    simp only [hsec, lintegral_const, zero_mul]
  have hae_prod : ∀ᵐ z ∂(μ.prod ν), F z.1 z.2 ≤ g z.2 := by
    rw [ae_iff]
    simpa only [not_le] using hprod_zero
  have hae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F x y ≤ g y :=
    Measure.ae_ae_of_ae_prod hae_prod
  refine essSup_le_of_ae_le (∫⁻ y, g y ∂ν) ?_
  filter_upwards [hae] with x hx
  exact lintegral_mono_ae hx

/-- **Minkowski's integral inequality** in `eLpNorm` form, covering all `1 ≤ p ≤ ∞` for jointly
measurable functions valued in `[0, ∞]`. -/
theorem eLpNorm_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    eLpNorm (fun x => ∫⁻ y, F x y ∂ν) p μ ≤
      ∫⁻ y, eLpNorm (fun x => F x y) p μ ∂ν := by
  have hint_meas : AEStronglyMeasurable (fun x => ∫⁻ y, F x y ∂ν) μ :=
    hF.lintegral_prod_right'.aestronglyMeasurable
  have hslice_meas : ∀ y, AEStronglyMeasurable (fun x => F x y) μ := fun y =>
    (hF.comp measurable_prodMk_right).aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [eLpNorm_exponent_top hint_meas]
    simp_rw [fun y => eLpNorm_exponent_top (hslice_meas y), eLpNormEssSup_eq_essSup_enorm,
      enorm_eq_self]
    exact essSup_lintegral_le hF
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_real : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hint_meas]
    simp_rw [fun y => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top (hslice_meas y),
      enorm_eq_self]
    exact lintegral_Lp_lintegral_le hp_real hF

end AnalysisBase.Lp
