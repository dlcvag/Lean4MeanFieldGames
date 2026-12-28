/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceShear
import AnalysisBase.BoundedVariation.DeformationTraceBasic

/-! # The layer profile of Gagliardo's extension, in chart coordinates

Gagliardo's construction (used by Temam and Strang, *Functions of bounded deformation* (1980),
p. 12, for the surjectivity of the trace) extends a function on the boundary into a thin layer. In
the coordinates `(s, y)` of a chart in which the domain is `{a y < s}`, the layer function is
`ζ(s, y) = 1 - ramp ((s - b y) / t)`, with `ramp = traceRamp 1` the smooth ramp from `0` (for
`s ≤ 1/2`) to `1` (for `s ≥ 1`) and `b` a smooth function within `t / 4` of `a`. It is `1` near the
graph, vanishes above `b + t`, and its gradient is the kernel `θ ((s - b) / t) / t` of total mass
one.

* `layerFn b t`: the layer function.
* `lintegral_theta_comp`: `∫ θ ((s - β) / t) / t ds = 1`.
* `lintegral_aboveGraph`: Fubini over the region above a graph.
* `lintegral_layer_le`: `∫_{a y < s} θ ((s - b y) / t) / t · G ≤ ∫ G₀` if `G ≤ G₀` where the
  kernel does not vanish.
* `norm_fderiv_layerFn_le`: the derivative of the layer function. -/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

/-- The kernel `θ`: the derivative of the smooth ramp from `0` to `1` on `[1/2, 1]`. -/
def layerTheta (σ : ℝ) : ℝ := deriv (traceRamp 1) σ

theorem layerTheta_nonneg (σ : ℝ) : 0 ≤ layerTheta σ := deriv_traceRamp_nonneg one_pos σ

theorem layerTheta_eq_zero {σ : ℝ} (h : σ ∉ Icc ((1 : ℝ) / 2) 1) : layerTheta σ = 0 :=
  deriv_traceRamp_eq_zero one_pos h

theorem continuous_layerTheta : Continuous layerTheta :=
  (contDiff_traceRamp (δ := 1)).continuous_deriv (by simp)

/-- The kernel `θ ((s - β) / t) / t` is integrable. -/
theorem integrable_theta_comp (β : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable fun s : ℝ => layerTheta ((s - β) / t) / t := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (continuous_layerTheta.comp ((continuous_id.sub continuous_const).div_const t)).div_const
      t
  · refine HasCompactSupport.intro (isCompact_Icc (a := β + t / 2) (b := β + t)) fun s hs => ?_
    have : (s - β) / t ∉ Icc ((1 : ℝ) / 2) 1 := by
      intro h
      apply hs
      constructor
      · have := (le_div_iff₀ ht).1 h.1
        linarith
      · have := (div_le_iff₀ ht).1 h.2
        linarith
    simp [layerTheta_eq_zero this]

theorem integral_theta_comp (β : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ s : ℝ, layerTheta ((s - β) / t) / t = 1 := by
  have h1 : (∫ s : ℝ, layerTheta ((s - β) / t) / t) = (∫ s : ℝ, layerTheta (s / t)) / t := by
    rw [integral_div]
    congr 1
    exact integral_sub_right_eq_self (fun s => layerTheta (s / t)) β
  rw [h1, Measure.integral_comp_div (fun σ => layerTheta σ) t, abs_of_pos ht]
  have : ∫ σ : ℝ, layerTheta σ = 1 := integral_deriv_traceRamp one_pos
  rw [smul_eq_mul, this]
  field_simp

theorem lintegral_theta_comp (β : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s : ℝ, ENNReal.ofReal (layerTheta ((s - β) / t) / t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_theta_comp β ht)
    (Eventually.of_forall fun s => div_nonneg (layerTheta_nonneg _) ht.le),
    integral_theta_comp β ht]
  simp

section Fubini

variable {a : E n → ℝ}

/-- **Fubini over the region above a graph.** -/
theorem lintegral_aboveGraph (ha : Continuous a) {F : ℝ × E n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in aboveGraph a, F p = ∫⁻ y, ∫⁻ s in Ioi (a y), F (s, y) := by
  rw [← lintegral_indicator (isOpen_aboveGraph ha).measurableSet, Measure.volume_eq_prod,
    lintegral_prod_symm _ ((hF.indicator (isOpen_aboveGraph ha).measurableSet).aemeasurable)]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  by_cases h : a y < s <;> simp [indicator, aboveGraph, h]

/-- **The layer kernel has mass one.** If `G ≤ G₀` where the kernel does not vanish, then
`∫_{a y < s} θ ((s - b y) / t) / t · G ≤ ∫ G₀`. -/
theorem lintegral_layer_le (ha : Continuous a) {b : E n → ℝ} (hb : Measurable b) {t : ℝ}
    (ht : 0 < t) {G : ℝ × E n → ℝ≥0∞} (hG : Measurable G) {G₀ : E n → ℝ≥0∞}
    (hle : ∀ p ∈ aboveGraph a, p.1 - b p.2 ∈ Icc (t / 2) t → G p ≤ G₀ p.2) :
    ∫⁻ p in aboveGraph a, ENNReal.ofReal (layerTheta ((p.1 - b p.2) / t) / t) * G p ≤
      ∫⁻ y, G₀ y := by
  have hm : Measurable fun p : ℝ × E n =>
      ENNReal.ofReal (layerTheta ((p.1 - b p.2) / t) / t) * G p :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_layerTheta.measurable.comp
        ((measurable_fst.sub (hb.comp measurable_snd)).div_const t)).div_const t)).mul hG
  rw [lintegral_aboveGraph ha hm]
  refine lintegral_mono fun y => ?_
  have hmeas : Measurable fun s : ℝ => ENNReal.ofReal (layerTheta ((s - b y) / t) / t) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_layerTheta.comp ((continuous_id.sub continuous_const).div_const t)).div_const
        t).measurable
  calc ∫⁻ s in Ioi (a y), ENNReal.ofReal (layerTheta ((s - b y) / t) / t) * G (s, y)
      ≤ ∫⁻ s in Ioi (a y), ENNReal.ofReal (layerTheta ((s - b y) / t) / t) * G₀ y := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        by_cases hθ : layerTheta ((s - b y) / t) = 0
        · simp [hθ]
        · refine mul_le_mul_right (hle (s, y) hs ?_) _
          have hmem : (s - b y) / t ∈ Icc ((1 : ℝ) / 2) 1 := by
            by_contra h
            exact hθ (layerTheta_eq_zero h)
          obtain ⟨h1, h2⟩ := hmem
          constructor
          · have := (le_div_iff₀ ht).1 h1
            simp only
            linarith
          · have := (div_le_iff₀ ht).1 h2
            simp only
            linarith
    _ ≤ ∫⁻ s, ENNReal.ofReal (layerTheta ((s - b y) / t) / t) * G₀ y :=
        setLIntegral_le_lintegral _ _
    _ = G₀ y := by rw [lintegral_mul_const _ hmeas, lintegral_theta_comp (b y) ht, one_mul]

end Fubini

section Layer

/-- **The layer function** `1 - ramp ((s - b y) / t)` in chart coordinates `(s, y)`. -/
def layerFn (b : E n → ℝ) (t : ℝ) (p : ℝ × E n) : ℝ := 1 - traceRamp 1 ((p.1 - b p.2) / t)

variable {b : E n → ℝ} {t : ℝ}

theorem contDiff_layerFn (hb : ContDiff ℝ 1 b) (t : ℝ) : ContDiff ℝ 1 (layerFn b t) :=
  contDiff_const.sub ((contDiff_traceRamp (δ := 1)).of_le (by simp) |>.comp
    ((contDiff_fst.sub (hb.comp contDiff_snd)).div_const t))

theorem layerFn_nonneg (b : E n → ℝ) (t : ℝ) (p : ℝ × E n) : 0 ≤ layerFn b t p :=
  sub_nonneg.2 (traceRamp_le_one _ _)

theorem layerFn_le_one (b : E n → ℝ) (t : ℝ) (p : ℝ × E n) : layerFn b t p ≤ 1 :=
  sub_le_self _ (traceRamp_nonneg _ _)

theorem layerFn_eq_one (ht : 0 < t) {p : ℝ × E n} (hp : p.1 ≤ b p.2 + t / 2) :
    layerFn b t p = 1 := by
  have : (p.1 - b p.2) / t ≤ 1 / 2 := by
    rw [div_le_iff₀ ht]
    linarith
  simp [layerFn, traceRamp_of_le one_pos this]

theorem layerFn_eq_zero (ht : 0 < t) {p : ℝ × E n} (hp : b p.2 + t ≤ p.1) :
    layerFn b t p = 0 := by
  have : 1 ≤ (p.1 - b p.2) / t := by
    rw [le_div_iff₀ ht]
    linarith
  simp [layerFn, traceRamp_of_ge one_pos this]

/-- **The derivative of the layer function.** -/
theorem abs_fderiv_layerFn_le (hb : ContDiff ℝ 1 b) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y v, |fderiv ℝ b y v| ≤ L * ‖v‖) (ht : 0 < t) (p α : ℝ × E n) :
    |fderiv ℝ (layerFn b t) p α| ≤
      (1 + L) * (layerTheta ((p.1 - b p.2) / t) / t) * ‖α‖ := by
  have hbd : DifferentiableAt ℝ b p.2 := (hb.differentiable (by simp)) _
  have h1 : HasFDerivAt (fun q : ℝ × E n => (q.1 - b q.2) / t)
      (t⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (E n) - (fderiv ℝ b p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (E n)))) p := by
    have hfst : HasFDerivAt (fun q : ℝ × E n => q.1) (ContinuousLinearMap.fst ℝ ℝ (E n)) p :=
      hasFDerivAt_fst
    have hb2 : HasFDerivAt (fun q : ℝ × E n => b q.2)
        ((fderiv ℝ b p.2).comp (ContinuousLinearMap.snd ℝ ℝ (E n))) p :=
      hbd.hasFDerivAt.comp p hasFDerivAt_snd
    have h0 : HasFDerivAt (fun q : ℝ × E n => q.1 - b q.2)
        (ContinuousLinearMap.fst ℝ ℝ (E n) - (fderiv ℝ b p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (E n))) p := hfst.sub hb2
    have h5 := h0.const_smul t⁻¹
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp [div_eq_inv_mul]
  have h2 : HasDerivAt (traceRamp 1) (layerTheta ((p.1 - b p.2) / t)) ((p.1 - b p.2) / t) :=
    ((contDiff_traceRamp (δ := 1)).differentiable (by simp) _).hasDerivAt
  have h3 := (h2.comp_hasFDerivAt p h1).const_sub 1
  have h4 : fderiv ℝ (layerFn b t) p = _ := h3.fderiv
  rw [h4]
  simp only [neg_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [abs_neg, abs_mul, abs_of_nonneg (layerTheta_nonneg _), abs_mul,
    abs_of_pos (inv_pos.2 ht)]
  have hα1 : |α.1| ≤ ‖α‖ := by simpa using norm_fst_le α
  have hα2 : ‖α.2‖ ≤ ‖α‖ := norm_snd_le α
  have hd : |α.1 - (fderiv ℝ b p.2) α.2| ≤ (1 + L) * ‖α‖ := by
    refine (abs_sub _ _).trans ?_
    have := hL p.2 α.2
    nlinarith [mul_le_mul_of_nonneg_left hα2 hL0]
  calc layerTheta ((p.1 - b p.2) / t) * (t⁻¹ * |α.1 - (fderiv ℝ b p.2) α.2|)
      ≤ layerTheta ((p.1 - b p.2) / t) * (t⁻¹ * ((1 + L) * ‖α‖)) := by
        gcongr
        exact layerTheta_nonneg _
    _ = _ := by ring

end Layer

end

end AnalysisBase.BoundedVariation
