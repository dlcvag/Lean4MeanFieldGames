/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxEndpointBounds
import AnalysisBase.Sobolev.BoxPoincareEndpoint

/-!
# Poincaré inequalities for `C¹` functions on an interval and on a box

This module proves the classical Poincaré inequalities for `C¹` functions on a closed interval
`Set.Icc a b ⊂ ℝ` and on a closed coordinate box `Set.Icc a b` in `Fin n → ℝ`:

1. `AnalysisBase.Sobolev.interval_c1_poincare` (`Interval-C1-Poincare`, Brezis, Proposition 8.13,
   printed p. 218): for `1 ≤ p < ∞` and `u` of class `C¹` near `[a, b]` with `u a = 0`,
   `‖u‖_{L^p(a, b)} ≤ (b - a) ‖u'‖_{L^p(a, b)}`.
2. `AnalysisBase.Sobolev.box_c1_poincare_face` (`Box-C1-Poincare-Face`, Brezis, Proposition 8.13,
   printed p. 218, along the coordinate lines of a box): for `1 ≤ p ≤ ∞` (finite `p` is
   `box_c1_poincare_face_of_ne_top`, `p = ∞` is `box_c1_poincare_face_top`) and `u` of class `C¹`
   near `Set.Icc a b` in `Fin (n + 1) → ℝ` vanishing on the lower `i`-th face `x i = a i`,
   `‖u‖_{L^p(box)} ≤ (b i - a i) ‖∂ᵢu‖_{L^p(box)}`.
3. `AnalysisBase.Sobolev.box_c1_poincare_wirtinger` (`Box-C1-Poincare-Wirtinger`, Evans, §5.8.1,
   Theorem 1, printed p. 290, specialized to a box): for `1 ≤ p < ∞` and `u` of class `C¹` near
   `Set.Icc a b` in `Fin n → ℝ`,
   `‖u - ⨍ y in Icc a b, u y‖_{L^p(box)} ≤ 2^n (∑ j, (b j - a j)) ∑ i, ‖∂ᵢu‖_{L^p(box)}`.
4. `AnalysisBase.Sobolev.box_c1_poincare_face_top`: the `p = ∞` endpoint of 2, with the same
   constant `b i - a i`; 2 splits on `p = ⊤` and calls it.
5. `AnalysisBase.Sobolev.interval_c1_poincare_top`: the `p = ∞` endpoint of 1, using the
   fundamental theorem of calculus followed by the `L¹`–`L^∞` integral bound.
6. `AnalysisBase.Sobolev.box_c1_poincare_wirtinger_top`, imported from `BoxPoincareEndpoint`:
   the `p = ∞` box project lemma, proved by coordinate telescoping and averaging.
-/

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev

private theorem continuousOn_of_contDiffAt_one {α E : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} {f : α → E} (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ContinuousOn f s :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

private theorem continuousOn_deriv_of_contDiffAt_one {a b : ℝ} {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    ContinuousOn (deriv u) (Icc a b) :=
  fun x hx =>
    (((hu x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt

private theorem continuousOn_partialDeriv_of_contDiffAt_one {n : ℕ} {a b : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin n) :
    ContinuousOn (fun x => fderiv ℝ u x (Pi.single i 1)) (Icc a b) :=
  fun x hx =>
    (((hu x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt

private theorem norm_sub_le_setIntegral_norm_deriv {a b : ℝ} {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖u x - u y‖ ≤ ∫ t in Icc a b, ‖deriv u t‖ := by
  have hcont_deriv : ContinuousOn (deriv u) (Icc a b) := continuousOn_deriv_of_contDiffAt_one hu
  have hsub : uIcc y x ⊆ Icc a b := uIcc_subset_Icc hy hx
  have hderiv : ∀ t ∈ uIcc y x, HasDerivAt u (deriv u t) t :=
    fun t ht => ((hu t (hsub ht)).differentiableAt (by norm_num)).hasDerivAt
  have hint : IntervalIntegrable (deriv u) volume y x :=
    (hcont_deriv.mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  exact setIntegral_mono_set hcont_deriv.norm.integrableOn_Icc
    (Eventually.of_forall fun _ => norm_nonneg _)
    (uIoc_subset_uIcc.trans hsub).eventuallyLE

private theorem eLpNorm_le_of_ae_bound_setIntegral_norm {a b : ℝ} (_hle : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hb : ∀ x ∈ Icc a b, ‖f x‖ ≤ ∫ t in Icc a b, ‖g t‖) :
    eLpNorm f p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm g p (volume.restrict (Icc a b)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hμ_univ : μ univ = ENNReal.ofReal (b - a) := by
    simp [μ, Real.volume_Icc]
  have hf_meas : AEStronglyMeasurable f μ := hf.aestronglyMeasurable measurableSet_Icc
  have hg_meas : AEStronglyMeasurable g μ := hg.aestronglyMeasurable measurableSet_Icc
  have hg_int : Integrable g μ := hg.integrableOn_Icc
  have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∫ t in Icc a b, ‖g t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hb x hx
  have h1 : eLpNorm f p μ ≤
      ENNReal.ofReal (b - a) ^ p.toReal⁻¹ * eLpNorm g 1 μ := by
    calc
      eLpNorm f p μ ≤ μ univ ^ p.toReal⁻¹ * ENNReal.ofReal (∫ t in Icc a b, ‖g t‖) :=
        eLpNorm_le_of_ae_bound hf_meas hae
      _ = ENNReal.ofReal (b - a) ^ p.toReal⁻¹ * eLpNorm g 1 μ := by
        rw [hμ_univ, eLpNorm_one_eq_lintegral_enorm hg_meas,
          ofReal_integral_norm_eq_lintegral_enorm hg_int]
  have h2 : eLpNorm g 1 μ ≤
      eLpNorm g p μ * ENNReal.ofReal (b - a) ^ (1 - p.toReal⁻¹) := by
    simpa [hμ_univ, one_div] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg_meas
  have h1p_nonneg : 0 ≤ 1 - p.toReal⁻¹ := by
    rw [sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
  calc
    eLpNorm f p μ ≤ ENNReal.ofReal (b - a) ^ p.toReal⁻¹ *
        (eLpNorm g p μ * ENNReal.ofReal (b - a) ^ (1 - p.toReal⁻¹)) :=
      h1.trans (mul_le_mul_right h2 _)
    _ = (ENNReal.ofReal (b - a) ^ p.toReal⁻¹ *
        ENNReal.ofReal (b - a) ^ (1 - p.toReal⁻¹)) * eLpNorm g p μ := by
      rw [mul_comm (eLpNorm g p μ), mul_assoc]
    _ = ENNReal.ofReal (b - a) * eLpNorm g p μ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) h1p_nonneg,
        add_sub_cancel, ENNReal.rpow_one]

/-- **Poincaré's inequality on a bounded interval for `C¹` functions vanishing at the left
endpoint** (Brezis, Proposition 8.13, printed p. 218): if `1 ≤ p < ∞` and `u : ℝ → ℝ` is `C¹` near
`Icc a b` (`a ≤ b`) with `u a = 0`, then `‖u‖_{L^p(a, b)} ≤ (b - a) ‖u'‖_{L^p(a, b)}`. -/
theorem interval_c1_poincare {a b : ℝ} (hle : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (hua : u a = 0) :
    eLpNorm u p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm (deriv u) p (volume.restrict (Icc a b)) := by
  have _ := hp_top
  refine eLpNorm_le_of_ae_bound_setIntegral_norm hle hp
    (continuousOn_of_contDiffAt_one hu) (continuousOn_deriv_of_contDiffAt_one hu) fun x hx => ?_
  have h := norm_sub_le_setIntegral_norm_deriv hu hx (left_mem_Icc.mpr hle)
  rwa [hua, sub_zero] at h

/-- Poincaré inequality at the endpoint p = ∞ for a function that is `C¹` near a closed
interval and vanishes at its left endpoint. -/
theorem interval_c1_poincare_top {a b : ℝ} (hle : a ≤ b)
    {u : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (hua : u a = 0) :
    eLpNorm u ⊤ (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm (deriv u) ⊤ (volume.restrict (Icc a b)) := by
  rcases hle.eq_or_lt with rfl | hlt
  · rw [Measure.restrict_eq_zero.mpr (show volume (Icc a a) = 0 by simp)]
    simp
  · refine eLpNorm_le_of_ae_bound_setIntegral_norm hlt.le le_top
      (continuousOn_of_contDiffAt_one hu) (continuousOn_deriv_of_contDiffAt_one hu) fun x hx => ?_
    have h := norm_sub_le_setIntegral_norm_deriv hu hx (left_mem_Icc.mpr hlt.le)
    rwa [hua, sub_zero] at h

/-- One-dimensional Poincaré–Wirtinger inequality on `[a, b]` for `C¹` functions. -/
private theorem interval_c1_poincare_wirtinger {a b : ℝ} (hle : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    eLpNorm (fun x => u x - ⨍ y in Icc a b, u y) p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm (deriv u) p (volume.restrict (Icc a b)) := by
  rcases hle.eq_or_lt with rfl | hlt
  · have hvol : volume (Icc a a) = 0 := by simp
    rw [Measure.restrict_eq_zero.mpr hvol]
    simp
  · have hu_cont : ContinuousOn u (Icc a b) := continuousOn_of_contDiffAt_one hu
    refine eLpNorm_le_of_ae_bound_setIntegral_norm hlt.le hp
      (hu_cont.sub continuousOn_const) (continuousOn_deriv_of_contDiffAt_one hu) fun x hx => ?_
    let ν : Measure ℝ := (volume (Icc a b))⁻¹ • volume.restrict (Icc a b)
    have hvol_ne_zero : volume (Icc a b) ≠ 0 := by
      rw [Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
    have hvol_ne_top : volume (Icc a b) ≠ ⊤ := by
      simp [Real.volume_Icc]
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
            ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top]⟩
    have hu_int_ν : Integrable u ν :=
      hu_cont.integrableOn_Icc.smul_measure (ENNReal.inv_ne_top.mpr hvol_ne_zero)
    have heq : u x - ⨍ y in Icc a b, u y = ∫ y, (u x - u y) ∂ν := by
      rw [setAverage_eq', integral_sub (integrable_const (u x)) hu_int_ν]
      congr 1
      simp
    rw [heq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound : ∀ᵐ y ∂ν, ‖u x - u y‖ ≤ ∫ t in Icc a b, ‖deriv u t‖ := by
      have hy_mem : ∀ᵐ y ∂ν, y ∈ Icc a b :=
        Measure.ae_smul_measure_le _ (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hy_mem] with y hy
      exact norm_sub_le_setIntegral_norm_deriv hu hx hy
    have h_norm_int : Integrable (fun y => ‖u x - u y‖) ν :=
      ((integrable_const (u x)).sub hu_int_ν).norm
    simpa using integral_mono_ae h_norm_int (integrable_const _) hbound

private theorem eLpNorm_rpow_toReal_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

private theorem interval_c1_poincare_wirtinger_power {a b : ℝ} (hle : a ≤ b)
    {u : ℝ → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x in Icc a b, ‖u x - ⨍ y in Icc a b, u y‖ₑ ^ q) ≤
      ENNReal.ofReal (b - a) ^ q * ∫⁻ x in Icc a b, ‖deriv u x‖ₑ ^ q := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq
  have hp_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = q := ENNReal.toReal_ofReal (zero_le_one.trans hq)
  have hu_meas : AEStronglyMeasurable (fun x => u x - ⨍ y in Icc a b, u y)
      (volume.restrict (Icc a b)) :=
    ((continuousOn_of_contDiffAt_one hu).sub continuousOn_const).aestronglyMeasurable
      measurableSet_Icc
  have hd_meas : AEStronglyMeasurable (deriv u) (volume.restrict (Icc a b)) :=
    (continuousOn_deriv_of_contDiffAt_one hu).aestronglyMeasurable measurableSet_Icc
  have h := ENNReal.rpow_le_rpow (interval_c1_poincare_wirtinger hle hp hu)
    (by linarith : 0 ≤ p.toReal)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p.toReal),
    eLpNorm_rpow_toReal_eq_lintegral hp hp_top hu_meas,
    eLpNorm_rpow_toReal_eq_lintegral hp hp_top hd_meas, hp_toReal] at h
  exact h

private theorem insertNth_mem_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {c : ℝ} (hc : c ∈ Icc (a i) (b i)) {x : Fin n → ℝ}
    (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth c x ∈ Icc a b := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · simpa using hc.1
    · simpa using hx.1 k
  · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · simpa using hc.2
    · simpa using hx.2 k

private theorem insertNth_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    i.insertNth t y = i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp
  · simp

private theorem contDiff_insertNth_left {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => (i.insertNth t y : Fin (n + 1) → ℝ)) := by
  have heq : (fun t : ℝ => (i.insertNth t y : Fin (n + 1) → ℝ)) =
      fun t : ℝ => i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) :=
    funext fun t => insertNth_eq_add_smul i t y
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem hasDerivAt_insertNth_left {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (i.insertNth s y : Fin (n + 1) → ℝ)) (Pi.single i 1) t := by
  have heq : (fun s : ℝ => (i.insertNth s y : Fin (n + 1) → ℝ)) =
      fun s : ℝ => (i.insertNth (0 : ℝ) y : Fin (n + 1) → ℝ) + s • Pi.single i (1 : ℝ) :=
    funext fun s => insertNth_eq_add_smul i s y
  rw [heq]
  simpa using
    ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
      (i.insertNth (0 : ℝ) y : Fin (n + 1) → ℝ)

private theorem contDiffAt_comp_insertNth_left {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (i : Fin (n + 1)) {y : Fin n → ℝ} (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove))
    {t : ℝ} (ht : t ∈ Icc (a i) (b i)) :
    ContDiffAt ℝ 1 (fun s => u (i.insertNth s y)) t :=
  (hu (i.insertNth t y) (insertNth_mem_Icc i ht hy)).comp t
    (contDiff_insertNth_left i y).contDiffAt

private theorem deriv_comp_insertNth_left {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (i : Fin (n + 1)) {y : Fin n → ℝ} (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove))
    {t : ℝ} (ht : t ∈ Icc (a i) (b i)) :
    deriv (fun s => u (i.insertNth s y)) t = fderiv ℝ u (i.insertNth t y) (Pi.single i 1) := by
  have hdu : DifferentiableAt ℝ u (i.insertNth t y) :=
    (hu (i.insertNth t y) (insertNth_mem_Icc i ht hy)).differentiableAt (by norm_num)
  exact (hdu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth_left i y t)).deriv

private theorem continuous_insertNth_uncurry {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun z : ℝ × (Fin n → ℝ) => (i.insertNth z.1 z.2 : Fin (n + 1) → ℝ)) := by
  refine continuous_pi fun j => ?_
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simpa using continuous_fst
  · simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply k).comp continuous_snd

private theorem setLIntegral_box_eq_iterated {n : ℕ} {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable (fun z : ℝ × (Fin n → ℝ) => f (i.insertNth z.1 z.2))
      ((volume.prod volume).restrict
        (Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)))) :
    (∫⁻ x in Icc a b, f x) =
      ∫⁻ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ∫⁻ t in Icc (a i) (b i), f (i.insertNth t y) := by
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have heIcc : e ⁻¹' Icc a b = Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc a b).trans (Icc_prod_eq _ _)
  rw [← hem.setLIntegral_comp_preimage_emb e.measurableEmbedding f (Icc a b),
    heIcc, Measure.volume_eq_prod]
  exact setLIntegral_prod_symm (fun z => f (e z)) hf

private theorem setLIntegral_box_eq_iterated_left {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable (fun z : ℝ × (Fin n → ℝ) => f (i.insertNth z.1 z.2))
      ((volume.prod volume).restrict
        (Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)))) :
    (∫⁻ x in Icc a b, f x) =
      ∫⁻ t in Icc (a i) (b i),
        ∫⁻ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth t y) := by
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have heIcc : e ⁻¹' Icc a b = Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc a b).trans (Icc_prod_eq _ _)
  rw [← hem.setLIntegral_comp_preimage_emb e.measurableEmbedding f (Icc a b),
    heIcc, Measure.volume_eq_prod]
  exact setLIntegral_prod (fun z => f (e z)) hf

/-- **Poincaré's inequality on a box for `C¹` functions vanishing on one coordinate face**
(Brezis, Proposition 8.13, printed p. 218, applied along the `i`-th coordinate lines): if
`1 ≤ p < ∞` and `u` is `C¹` near the closed box `Icc a b` (`a ≤ b`) in `Fin (n + 1) → ℝ` with
`u = 0` on the lower `i`-th face `x i = a i`, then
`‖u‖_{L^p(Icc a b)} ≤ (b i - a i) ‖∂ᵢu‖_{L^p(Icc a b)}`. -/
theorem box_c1_poincare_face_of_ne_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
    (hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
    eLpNorm u p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b i - a i) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (volume.restrict (Icc a b)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let q := p.toReal
  have hu_cont : ContinuousOn u (Icc a b) := continuousOn_of_contDiffAt_one hu
  have hdu_cont : ContinuousOn (fun x => fderiv ℝ u x (Pi.single i 1)) (Icc a b) :=
    continuousOn_partialDeriv_of_contDiffAt_one hu i
  have hmaps : MapsTo (fun z : ℝ × (Fin n → ℝ) => i.insertNth z.1 z.2)
      (Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Icc a b) :=
    fun z hz => insertNth_mem_Icc i hz.1 hz.2
  have hu_prod_meas : AEMeasurable (fun z : ℝ × (Fin n → ℝ) => ‖u (i.insertNth z.1 z.2)‖ₑ ^ q)
      ((volume.prod volume).restrict
        (Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) :=
    ((hu_cont.comp (continuous_insertNth_uncurry i).continuousOn hmaps).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)).enorm.pow_const q
  have hdu_prod_meas : AEMeasurable
      (fun z : ℝ × (Fin n → ℝ) => ‖fderiv ℝ u (i.insertNth z.1 z.2) (Pi.single i 1)‖ₑ ^ q)
      ((volume.prod volume).restrict
        (Icc (a i) (b i) ×ˢ Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) :=
    ((hdu_cont.comp (continuous_insertNth_uncurry i).continuousOn hmaps).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)).enorm.pow_const q
  have hfibre : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (∫⁻ t in Icc (a i) (b i), ‖u (i.insertNth t y)‖ₑ ^ q) ≤
        ENNReal.ofReal (b i - a i) ^ q *
          ∫⁻ t in Icc (a i) (b i), ‖fderiv ℝ u (i.insertNth t y) (Pi.single i 1)‖ₑ ^ q := by
    intro y hy
    let g : ℝ → ℝ := fun t => u (i.insertNth t y)
    have hg : ∀ t ∈ Icc (a i) (b i), ContDiffAt ℝ 1 g t :=
      fun t ht => contDiffAt_comp_insertNth_left hu i hy ht
    have h1d := interval_c1_poincare (hle i) hp hp_top hg (hu_face y hy)
    have hpow := ENNReal.rpow_le_rpow h1d hq0.le
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc (a i) (b i))) :=
      (continuousOn_of_contDiffAt_one hg).aestronglyMeasurable measurableSet_Icc
    have hdg_meas : AEStronglyMeasurable (deriv g) (volume.restrict (Icc (a i) (b i))) :=
      (continuousOn_deriv_of_contDiffAt_one hg).aestronglyMeasurable measurableSet_Icc
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      eLpNorm_rpow_toReal_eq_lintegral hp hp_top hg_meas,
      eLpNorm_rpow_toReal_eq_lintegral hp hp_top hdg_meas] at hpow
    have hcongr : EqOn (fun t => ‖deriv g t‖ₑ ^ q)
        (fun t => ‖fderiv ℝ u (i.insertNth t y) (Pi.single i 1)‖ₑ ^ q) (Icc (a i) (b i)) := by
      intro t ht
      dsimp only [g]
      rw [deriv_comp_insertNth_left hu i hy ht]
    rwa [setLIntegral_congr_fun measurableSet_Icc hcongr] at hpow
  have hbox_pow : (∫⁻ x in Icc a b, ‖u x‖ₑ ^ q) ≤
      ENNReal.ofReal (b i - a i) ^ q *
        ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i 1)‖ₑ ^ q := by
    rw [setLIntegral_box_eq_iterated i hu_prod_meas,
      setLIntegral_box_eq_iterated i hdu_prod_meas,
      ← lintegral_const_mul'']
    · exact setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hfibre)
    · have hm := hdu_prod_meas
      rw [← Measure.prod_restrict] at hm
      exact hm.prod_swap.lintegral_prod_right'
  have hpow_inv := ENNReal.rpow_le_rpow hbox_pow (one_div_nonneg.mpr hq0.le)
  have hu_box_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)) :=
    hu_cont.aestronglyMeasurable measurableSet_Icc
  have hdu_box_meas : AEStronglyMeasurable (fun x => fderiv ℝ u x (Pi.single i 1))
      (volume.restrict (Icc a b)) :=
    hdu_cont.aestronglyMeasurable measurableSet_Icc
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hpow_inv
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hu_box_meas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hdu_box_meas]
  exact hpow_inv

private theorem probability_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {q : ℝ} (hq : 1 ≤ q) : (∫⁻ x, f x ∂μ) ^ q ≤ ∫⁻ x, f x ^ q ∂μ := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.HolderConjugate.conjExponent hq) hf (f := f) (g := fun _ => 1)
    aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have hh := ENNReal.rpow_le_rpow h (zero_lt_one.trans hq).le
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (zero_lt_one.trans hq).ne',
    ENNReal.rpow_one] using hh

private theorem setLIntegral_const_enorm_setAverage_rpow_le {a b : ℝ} (hlt : a < b)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ _t in Icc a b, ‖⨍ s in Icc a b, f s‖ₑ ^ q) ≤
      ∫⁻ s in Icc a b, ‖f s‖ₑ ^ q := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hvol_ne_zero : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
  have hvol_ne_top : volume (Icc a b) ≠ ⊤ := by
    simp [Real.volume_Icc]
  let ν : Measure ℝ := (volume (Icc a b))⁻¹ • μ
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top]⟩
  have hf_ν : AEMeasurable (fun s => ‖f s‖ₑ) ν :=
    hf.enorm.mono_ac Measure.smul_absolutelyContinuous
  have h1 : ‖⨍ s in Icc a b, f s‖ₑ ^ q ≤
      (volume (Icc a b))⁻¹ * ∫⁻ s in Icc a b, ‖f s‖ₑ ^ q := by
    rw [setAverage_eq']
    have hnorm : ‖∫ s, f s ∂ν‖ₑ ^ q ≤ (∫⁻ s, ‖f s‖ₑ ∂ν) ^ q :=
      ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm f) (zero_le_one.trans hq)
    refine hnorm.trans ((probability_jensen hf_ν hq).trans_eq ?_)
    simp [ν, μ, lintegral_smul_measure]
  calc
    (∫⁻ _t in Icc a b, ‖⨍ s in Icc a b, f s‖ₑ ^ q) =
        ‖⨍ s in Icc a b, f s‖ₑ ^ q * volume (Icc a b) := by
      simp
    _ ≤ ((volume (Icc a b))⁻¹ * ∫⁻ s in Icc a b, ‖f s‖ₑ ^ q) * volume (Icc a b) :=
      mul_le_mul_left h1 _
    _ = (∫⁻ s in Icc a b, ‖f s‖ₑ ^ q) * ((volume (Icc a b))⁻¹ * volume (Icc a b)) := by
      ring
    _ = ∫⁻ s in Icc a b, ‖f s‖ₑ ^ q := by
      rw [ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top, mul_one]

private theorem setAverage_box_eq_iterated_zero {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContinuousOn u (Icc a b)) :
    (⨍ x in Icc a b, u x) =
      ⨍ s in Icc (a 0) (b 0),
        ⨍ z in Icc (a ∘ (0 : Fin (n + 1)).succAbove) (b ∘ (0 : Fin (n + 1)).succAbove),
          u ((0 : Fin (n + 1)).insertNth s z) := by
  let i0 : Fin (n + 1) := 0
  let I₀ : Set ℝ := Icc (a i0) (b i0)
  let Q' : Set (Fin n → ℝ) := Icc (a ∘ i0.succAbove) (b ∘ i0.succAbove)
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i0).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i0).symm _
  have heIcc : e ⁻¹' Icc a b = I₀ ×ˢ Q' :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i0).preimage_Icc a b).trans (Icc_prod_eq _ _)
  have hmaps : MapsTo (fun z : ℝ × (Fin n → ℝ) => i0.insertNth z.1 z.2) (I₀ ×ˢ Q') (Icc a b) :=
    fun z hz => insertNth_mem_Icc i0 hz.1 hz.2
  have hu_prod_int : IntegrableOn (fun z : ℝ × (Fin n → ℝ) => u (e z)) (I₀ ×ˢ Q') :=
    (hu.comp (continuous_insertNth_uncurry i0).continuousOn hmaps).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint_eq : (∫ x in Icc a b, u x) =
      ∫ s in I₀, ∫ z in Q', u (i0.insertNth s z) := by
    rw [← hem.setIntegral_preimage_emb e.measurableEmbedding u (Icc a b),
      heIcc, Measure.volume_eq_prod]
    exact setIntegral_prod (fun z => u (e z)) (by rwa [Measure.volume_eq_prod] at hu_prod_int)
  have hvol_eq : volume (Icc a b) = volume I₀ * volume Q' := by
    rw [← hem.measure_preimage_emb e.measurableEmbedding (Icc a b),
      heIcc, Measure.volume_eq_prod, Measure.prod_prod]
  have hvol_real_eq : volume.real (Icc a b) = volume.real I₀ * volume.real Q' := by
    simp only [measureReal_def, hvol_eq, ENNReal.toReal_mul]
  simp only [setAverage_eq, smul_eq_mul]
  rw [hint_eq, hvol_real_eq, mul_inv, mul_assoc, ← integral_const_mul]

private def insertZeroCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun k => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) k

private theorem insertNth_zero_eq_add_insertZeroCLM {n : ℕ} (s : ℝ) (y : Fin n → ℝ) :
    (0 : Fin (n + 1)).insertNth s y = Pi.single 0 s + insertZeroCLM n y := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [insertZeroCLM]
  · simp [insertZeroCLM]

private theorem insertZeroCLM_single {n : ℕ} (j : Fin n) :
    insertZeroCLM n (Pi.single j (1 : ℝ)) = Pi.single ((0 : Fin (n + 1)).succAbove j) (1 : ℝ) := by
  ext k
  refine Fin.cases ?_ (fun m => ?_) k
  · simp [insertZeroCLM]
  · simp [insertZeroCLM, Pi.single_apply, Fin.succ_inj]

private theorem contDiffAt_comp_insertNth_right {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    {s : ℝ} (hs : s ∈ Icc (a 0) (b 0))
    {y : Fin n → ℝ} (hy : y ∈ Icc (a ∘ (0 : Fin (n + 1)).succAbove)
      (b ∘ (0 : Fin (n + 1)).succAbove)) :
    ContDiffAt ℝ 1 (fun z => u ((0 : Fin (n + 1)).insertNth s z)) y := by
  have heq : (fun z : Fin n → ℝ => ((0 : Fin (n + 1)).insertNth s z : Fin (n + 1) → ℝ)) =
      fun z => Pi.single 0 s + insertZeroCLM n z :=
    funext fun z => insertNth_zero_eq_add_insertZeroCLM s z
  have h_aff :
      ContDiff ℝ 1 (fun z : Fin n → ℝ => ((0 : Fin (n + 1)).insertNth s z : Fin (n + 1) → ℝ)) := by
    rw [heq]
    exact contDiff_const.add (insertZeroCLM n).contDiff
  exact (hu _ (insertNth_mem_Icc 0 hs hy)).comp y h_aff.contDiffAt

private theorem fderiv_comp_insertNth_right {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    {s : ℝ} (hs : s ∈ Icc (a 0) (b 0))
    {y : Fin n → ℝ} (hy : y ∈ Icc (a ∘ (0 : Fin (n + 1)).succAbove)
      (b ∘ (0 : Fin (n + 1)).succAbove)) (j : Fin n) :
    fderiv ℝ (fun z => u ((0 : Fin (n + 1)).insertNth s z)) y (Pi.single j 1) =
      fderiv ℝ u ((0 : Fin (n + 1)).insertNth s y)
        (Pi.single ((0 : Fin (n + 1)).succAbove j) 1) := by
  have hdu : DifferentiableAt ℝ u ((0 : Fin (n + 1)).insertNth s y) :=
    (hu _ (insertNth_mem_Icc 0 hs hy)).differentiableAt (by norm_num)
  have heq : (fun z : Fin n → ℝ => ((0 : Fin (n + 1)).insertNth s z : Fin (n + 1) → ℝ)) =
      fun z => Pi.single 0 s + insertZeroCLM n z :=
    funext fun z => insertNth_zero_eq_add_insertZeroCLM s z
  have h_aff : HasFDerivAt
      (fun z : Fin n → ℝ => ((0 : Fin (n + 1)).insertNth s z : Fin (n + 1) → ℝ))
      (insertZeroCLM n) y := by
    rw [heq]
    simpa using (insertZeroCLM n).hasFDerivAt.const_add (Pi.single 0 s)
  have hcomp : fderiv ℝ (fun z => u ((0 : Fin (n + 1)).insertNth s z)) y =
      (fderiv ℝ u ((0 : Fin (n + 1)).insertNth s y)).comp (insertZeroCLM n) :=
    (hdu.hasFDerivAt.comp y h_aff).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, insertZeroCLM_single j]

private theorem box_c1_poincare_wirtinger_power :
    ∀ {n : ℕ} {a b : Fin n → ℝ} (_hle : a ≤ b)
      {u : (Fin n → ℝ) → ℝ} (_hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
      {q : ℝ} (_hq : 1 ≤ q),
      (∫⁻ x in Icc a b, ‖u x - ⨍ y in Icc a b, u y‖ₑ ^ q) ≤
        (2 ^ n : ℝ≥0∞) ^ (q - 1) *
          ∑ i : Fin n, ENNReal.ofReal (b i - a i) ^ q *
            ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i 1)‖ₑ ^ q
  | 0, a, b, _, u, _, q, hq => by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hvol0 : volume (Icc a b) ≠ 0 := by simp [Real.volume_Icc_pi]
    have hvol_top : volume (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc_pi]
    have hzero : ∀ x : Fin 0 → ℝ, ‖u x - ⨍ y in Icc a b, u y‖ₑ ^ q = 0 := by
      intro x
      have hu_const : u = fun _ => u default := funext fun y => congrArg u (Subsingleton.elim y _)
      rw [hu_const, setAverage_const hvol0 hvol_top (u default), sub_self, enorm_zero,
        ENNReal.zero_rpow_of_pos hq0]
    simp [hzero]
  | n + 1, a, b, hle, u, hu, q, hq => by
    rcases em (∃ i : Fin (n + 1), a i = b i) with ⟨i, hi⟩ | hne
    · have hvol : volume (Icc a b) = 0 := by
        rw [Real.volume_Icc_pi, prod_eq_zero (mem_univ i)]
        simp [hi]
      rw [Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]
      simp
    · have hlt : ∀ i : Fin (n + 1), a i < b i :=
        fun i => (hle i).lt_of_ne fun h => hne ⟨i, h⟩
      let i0 : Fin (n + 1) := 0
      let I₀ : Set ℝ := Icc (a i0) (b i0)
      let a' : Fin n → ℝ := a ∘ i0.succAbove
      let b' : Fin n → ℝ := b ∘ i0.succAbove
      let Q' : Set (Fin n → ℝ) := Icc a' b'
      have hle' : a' ≤ b' := fun j => hle (i0.succAbove j)
      have hu_cont : ContinuousOn u (Icc a b) := continuousOn_of_contDiffAt_one hu
      have hmaps : MapsTo (fun z : ℝ × (Fin n → ℝ) => i0.insertNth z.1 z.2)
          (I₀ ×ˢ Q') (Icc a b) :=
        fun z hz => insertNth_mem_Icc i0 hz.1 hz.2
      have hU_cont : ContinuousOn (fun z : ℝ × (Fin n → ℝ) => u (i0.insertNth z.1 z.2))
          (I₀ ×ˢ Q') :=
        hu_cont.comp (continuous_insertNth_uncurry i0).continuousOn hmaps
      have hU_int : Integrable (fun z : ℝ × (Fin n → ℝ) => u (i0.insertNth z.1 z.2))
          ((volume.restrict I₀).prod (volume.restrict Q')) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hU_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      let m : (Fin n → ℝ) → ℝ := fun y => ⨍ s in I₀, u (i0.insertNth s y)
      let u₁ : ℝ → ℝ := fun s => ⨍ z in Q', u (i0.insertNth s z)
      let ubar : ℝ := ⨍ x in Icc a b, u x
      have hm_meas : AEStronglyMeasurable m (volume.restrict Q') := by
        simp only [m, setAverage_eq]
        exact hU_int.integral_prod_right.aestronglyMeasurable.const_smul (volume.real I₀)⁻¹
      have hu₁_int : IntegrableOn u₁ I₀ := by
        simp only [IntegrableOn, u₁, setAverage_eq]
        exact hU_int.integral_prod_left.smul (volume.real Q')⁻¹
      have hubar_eq : ubar = ⨍ s in I₀, u₁ s := setAverage_box_eq_iterated_zero hu_cont
      have hsub_meas : AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) => ‖u (i0.insertNth z.1 z.2) - ubar‖ₑ ^ q)
          ((volume.prod volume).restrict (I₀ ×ˢ Q')) :=
        ((hU_cont.sub continuousOn_const).aestronglyMeasurable
          (measurableSet_Icc.prod measurableSet_Icc)).enorm.pow_const q
      have hterm1_meas : AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) => ‖u (i0.insertNth z.1 z.2) - m z.2‖ₑ ^ q)
          ((volume.restrict I₀).prod (volume.restrict Q')) :=
        (hU_int.aestronglyMeasurable.sub hm_meas.comp_snd).enorm.pow_const q
      have hterm2_meas : AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) => ‖m z.2 - ubar‖ₑ ^ q)
          ((volume.restrict I₀).prod (volume.restrict Q')) :=
        ((hm_meas.sub aestronglyMeasurable_const).comp_snd).enorm.pow_const q
      have hslice_sub_meas : AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) => ‖u (i0.insertNth z.1 z.2) - u₁ z.1‖ₑ ^ q)
          ((volume.restrict I₀).prod (volume.restrict Q')) :=
        (hU_int.aestronglyMeasurable.sub
          hu₁_int.aestronglyMeasurable.comp_fst).enorm.pow_const q
      have hpoint : ∀ y ∈ Q', ∀ t ∈ I₀,
          ‖u (i0.insertNth t y) - ubar‖ₑ ^ q ≤
            (2 : ℝ≥0∞) ^ (q - 1) *
              (‖u (i0.insertNth t y) - m y‖ₑ ^ q + ‖m y - ubar‖ₑ ^ q) := by
        intro y _ t _
        have htri : ‖u (i0.insertNth t y) - ubar‖ₑ ≤
            ‖u (i0.insertNth t y) - m y‖ₑ + ‖m y - ubar‖ₑ := by
          simpa [sub_add_sub_cancel] using
            enorm_add_le (u (i0.insertNth t y) - m y) (m y - ubar)
        exact (ENNReal.rpow_le_rpow htri (zero_le_one.trans hq)).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
      have h_lhs_le : (∫⁻ x in Icc a b, ‖u x - ubar‖ₑ ^ q) ≤
          (2 : ℝ≥0∞) ^ (q - 1) *
            ((∫⁻ y in Q', ∫⁻ t in I₀, ‖u (i0.insertNth t y) - m y‖ₑ ^ q) +
              ∫⁻ y in Q', ∫⁻ _t in I₀, ‖m y - ubar‖ₑ ^ q) := by
        rw [setLIntegral_box_eq_iterated i0 hsub_meas]
        have h_inner : ∀ y ∈ Q',
            (∫⁻ t in I₀, ‖u (i0.insertNth t y) - ubar‖ₑ ^ q) ≤
              (2 : ℝ≥0∞) ^ (q - 1) *
                ((∫⁻ t in I₀, ‖u (i0.insertNth t y) - m y‖ₑ ^ q) +
                  ∫⁻ _t in I₀, ‖m y - ubar‖ₑ ^ q) := by
          intro y hy
          have h_meas_y : AEMeasurable (fun t => ‖u (i0.insertNth t y) - m y‖ₑ ^ q)
              (volume.restrict I₀) :=
            (((continuousOn_of_contDiffAt_one
              (fun t ht => contDiffAt_comp_insertNth_left hu i0 hy ht)).sub
              continuousOn_const).aestronglyMeasurable measurableSet_Icc).enorm.pow_const q
          have h_add_meas : AEMeasurable
              (fun t => ‖u (i0.insertNth t y) - m y‖ₑ ^ q + ‖m y - ubar‖ₑ ^ q)
              (volume.restrict I₀) :=
            h_meas_y.add aemeasurable_const
          rw [← lintegral_add_left' h_meas_y, ← lintegral_const_mul'' _ h_add_meas]
          exact setLIntegral_mono_ae' measurableSet_Icc
            (Eventually.of_forall fun t ht => hpoint y hy t ht)
        have h1_meas_y : AEMeasurable
            (fun y => ∫⁻ t in I₀, ‖u (i0.insertNth t y) - m y‖ₑ ^ q)
            (volume.restrict Q') :=
          hterm1_meas.prod_swap.lintegral_prod_right'
        have h2_meas_y : AEMeasurable
            (fun y => ∫⁻ _t in I₀, ‖m y - ubar‖ₑ ^ q)
            (volume.restrict Q') :=
          hterm2_meas.prod_swap.lintegral_prod_right'
        have h_add_meas_y : AEMeasurable
            (fun y => (∫⁻ t in I₀, ‖u (i0.insertNth t y) - m y‖ₑ ^ q) +
              ∫⁻ _t in I₀, ‖m y - ubar‖ₑ ^ q)
            (volume.restrict Q') :=
          h1_meas_y.add h2_meas_y
        rw [← lintegral_add_left' h1_meas_y, ← lintegral_const_mul'' _ h_add_meas_y]
        exact setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall h_inner)
      have hdu0_prod_meas : AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) =>
            ‖fderiv ℝ u (i0.insertNth z.1 z.2) (Pi.single i0 1)‖ₑ ^ q)
          ((volume.prod volume).restrict (I₀ ×ˢ Q')) :=
        (((continuousOn_partialDeriv_of_contDiffAt_one hu i0).comp
          (continuous_insertNth_uncurry i0).continuousOn hmaps).aestronglyMeasurable
          (measurableSet_Icc.prod measurableSet_Icc)).enorm.pow_const q
      have h_first :
          (∫⁻ y in Q', ∫⁻ t in I₀, ‖u (i0.insertNth t y) - m y‖ₑ ^ q) ≤
            ENNReal.ofReal (b i0 - a i0) ^ q *
              ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i0 1)‖ₑ ^ q := by
        have h_y : ∀ y ∈ Q',
            (∫⁻ t in I₀, ‖u (i0.insertNth t y) - m y‖ₑ ^ q) ≤
              ENNReal.ofReal (b i0 - a i0) ^ q *
                ∫⁻ t in I₀, ‖fderiv ℝ u (i0.insertNth t y) (Pi.single i0 1)‖ₑ ^ q := by
          intro y hy
          have hg : ∀ t ∈ I₀, ContDiffAt ℝ 1 (fun s => u (i0.insertNth s y)) t :=
            fun t ht => contDiffAt_comp_insertNth_left hu i0 hy ht
          have h1d := interval_c1_poincare_wirtinger_power (hle i0) hg hq
          have hcongr : EqOn
              (fun t => ‖deriv (fun s => u (i0.insertNth s y)) t‖ₑ ^ q)
              (fun t => ‖fderiv ℝ u (i0.insertNth t y) (Pi.single i0 1)‖ₑ ^ q) I₀ := by
            intro t ht
            dsimp only
            rw [deriv_comp_insertNth_left hu i0 hy ht]
          rwa [setLIntegral_congr_fun measurableSet_Icc hcongr] at h1d
        rw [setLIntegral_box_eq_iterated i0 hdu0_prod_meas, ← lintegral_const_mul'']
        · exact setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall h_y)
        · have hm := hdu0_prod_meas
          rw [← Measure.prod_restrict] at hm
          exact hm.prod_swap.lintegral_prod_right'
      have h_second_step1 :
          (∫⁻ y in Q', ∫⁻ _t in I₀, ‖m y - ubar‖ₑ ^ q) ≤
            ∫⁻ s in I₀, ∫⁻ y in Q', ‖u (i0.insertNth s y) - u₁ s‖ₑ ^ q := by
        have h_y : ∀ y ∈ Q',
            (∫⁻ _t in I₀, ‖m y - ubar‖ₑ ^ q) ≤
              ∫⁻ s in I₀, ‖u (i0.insertNth s y) - u₁ s‖ₑ ^ q := by
          intro y hy
          have hy_int : IntegrableOn (fun s => u (i0.insertNth s y)) I₀ :=
            (continuousOn_of_contDiffAt_one
              (fun s hs => contDiffAt_comp_insertNth_left hu i0 hy hs)).integrableOn_Icc
          have hm_sub : m y - ubar = ⨍ s in I₀, (u (i0.insertNth s y) - u₁ s) := by
            rw [hubar_eq, ← setAverage_fun_sub hy_int hu₁_int]
          rw [hm_sub]
          exact setLIntegral_const_enorm_setAverage_rpow_le (hlt i0)
            (hy_int.aestronglyMeasurable.sub hu₁_int.aestronglyMeasurable) hq
        refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall h_y)).trans_eq ?_
        have h_prod_meas : AEMeasurable
            (fun z : ℝ × (Fin n → ℝ) => ‖u (i0.insertNth z.1 z.2) - u₁ z.1‖ₑ ^ q)
            ((volume.prod volume).restrict (I₀ ×ˢ Q')) := by
          rwa [Measure.prod_restrict] at hslice_sub_meas
        rw [← setLIntegral_prod_symm _ h_prod_meas, setLIntegral_prod _ h_prod_meas]
      have hdu_succ_meas : ∀ j : Fin n, AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) =>
            ‖fderiv ℝ u (i0.insertNth z.1 z.2) (Pi.single (i0.succAbove j) 1)‖ₑ ^ q)
          ((volume.prod volume).restrict (I₀ ×ˢ Q')) := fun j =>
        (((continuousOn_partialDeriv_of_contDiffAt_one hu (i0.succAbove j)).comp
          (continuous_insertNth_uncurry i0).continuousOn hmaps).aestronglyMeasurable
          (measurableSet_Icc.prod measurableSet_Icc)).enorm.pow_const q
      have h_second_step2 :
          (∫⁻ s in I₀, ∫⁻ y in Q', ‖u (i0.insertNth s y) - u₁ s‖ₑ ^ q) ≤
            (2 ^ n : ℝ≥0∞) ^ (q - 1) *
              ∑ j : Fin n, ENNReal.ofReal (b (i0.succAbove j) - a (i0.succAbove j)) ^ q *
                ∫⁻ x in Icc a b,
                  ‖fderiv ℝ u x (Pi.single (i0.succAbove j) 1)‖ₑ ^ q := by
        have h_s : ∀ s ∈ I₀,
            (∫⁻ y in Q', ‖u (i0.insertNth s y) - u₁ s‖ₑ ^ q) ≤
              (2 ^ n : ℝ≥0∞) ^ (q - 1) *
                ∑ j : Fin n, ENNReal.ofReal (b' j - a' j) ^ q *
                  ∫⁻ y in Q',
                    ‖fderiv ℝ u (i0.insertNth s y) (Pi.single (i0.succAbove j) 1)‖ₑ ^ q := by
          intro s hs
          have hus : ∀ y ∈ Q', ContDiffAt ℝ 1 (fun z => u (i0.insertNth s z)) y :=
            fun y hy => contDiffAt_comp_insertNth_right hu hs hy
          have h_ih := box_c1_poincare_wirtinger_power hle' hus hq
          refine h_ih.trans_eq ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine setLIntegral_congr_fun measurableSet_Icc fun y hy => ?_
          rw [fderiv_comp_insertNth_right hu hs hy j]
        refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall h_s)).trans_eq ?_
        have h_sum_meas : ∀ j ∈ (univ : Finset (Fin n)), AEMeasurable
            (fun s => ENNReal.ofReal (b' j - a' j) ^ q *
              ∫⁻ y in Q',
                ‖fderiv ℝ u (i0.insertNth s y) (Pi.single (i0.succAbove j) 1)‖ₑ ^ q)
            (volume.restrict I₀) := by
          intro j _
          have hm := hdu_succ_meas j
          rw [← Measure.prod_restrict] at hm
          exact hm.lintegral_prod_right'.const_mul _
        rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum univ h_sum_meas),
          lintegral_finsetSum' univ h_sum_meas]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm := hdu_succ_meas j
        rw [← Measure.prod_restrict] at hm
        rw [lintegral_const_mul'' _ hm.lintegral_prod_right']
        congr 1
        exact (setLIntegral_box_eq_iterated_left (a := a) (b := b) i0
          (f := fun x => ‖fderiv ℝ u x (Pi.single (i0.succAbove j) 1)‖ₑ ^ q)
          (hdu_succ_meas j)).symm
      have h_second :
          (∫⁻ y in Q', ∫⁻ _t in I₀, ‖m y - ubar‖ₑ ^ q) ≤
            (2 ^ n : ℝ≥0∞) ^ (q - 1) *
              ∑ j : Fin n, ENNReal.ofReal (b (i0.succAbove j) - a (i0.succAbove j)) ^ q *
                ∫⁻ x in Icc a b,
                  ‖fderiv ℝ u x (Pi.single (i0.succAbove j) 1)‖ₑ ^ q :=
        h_second_step1.trans h_second_step2
      have h_one_le_pow : (1 : ℝ≥0∞) ≤ (2 ^ n : ℝ≥0∞) ^ (q - 1) := by
        have h12 : (1 : ℝ≥0∞) ≤ 2 ^ n := by
          norm_cast
          exact Nat.one_le_two_pow
        simpa using ENNReal.rpow_le_rpow h12 (sub_nonneg.mpr hq)
      have h_first' :
          (∫⁻ y in Q', ∫⁻ t in I₀, ‖u (i0.insertNth t y) - m y‖ₑ ^ q) ≤
            (2 ^ n : ℝ≥0∞) ^ (q - 1) *
              (ENNReal.ofReal (b i0 - a i0) ^ q *
                ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i0 1)‖ₑ ^ q) :=
        h_first.trans (by
          simpa using mul_le_mul_left h_one_le_pow
            (ENNReal.ofReal (b i0 - a i0) ^ q *
              ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i0 1)‖ₑ ^ q))
      calc
        (∫⁻ x in Icc a b, ‖u x - ubar‖ₑ ^ q) ≤
            (2 : ℝ≥0∞) ^ (q - 1) *
              ((2 ^ n : ℝ≥0∞) ^ (q - 1) *
                (ENNReal.ofReal (b i0 - a i0) ^ q *
                  ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i0 1)‖ₑ ^ q) +
              (2 ^ n : ℝ≥0∞) ^ (q - 1) *
                ∑ j : Fin n, ENNReal.ofReal (b (i0.succAbove j) - a (i0.succAbove j)) ^ q *
                  ∫⁻ x in Icc a b,
                    ‖fderiv ℝ u x (Pi.single (i0.succAbove j) 1)‖ₑ ^ q) :=
          h_lhs_le.trans (mul_le_mul_right (add_le_add h_first' h_second) _)
        _ = ((2 : ℝ≥0∞) ^ (q - 1) * (2 ^ n : ℝ≥0∞) ^ (q - 1)) *
              ((ENNReal.ofReal (b i0 - a i0) ^ q *
                ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i0 1)‖ₑ ^ q) +
              ∑ j : Fin n, ENNReal.ofReal (b (i0.succAbove j) - a (i0.succAbove j)) ^ q *
                ∫⁻ x in Icc a b,
                  ‖fderiv ℝ u x (Pi.single (i0.succAbove j) 1)‖ₑ ^ q) := by
          rw [← mul_add, mul_assoc]
        _ = (2 ^ (n + 1) : ℝ≥0∞) ^ (q - 1) *
              ∑ i : Fin (n + 1), ENNReal.ofReal (b i - a i) ^ q *
                ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i 1)‖ₑ ^ q := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hq), ← pow_succ',
            Fin.sum_univ_succAbove _ i0]

/-- **Poincaré–Wirtinger inequality on a box for `C¹` functions** (Evans, §5.8.1, Theorem 1,
printed p. 290, specialized to a closed coordinate box `Icc a b` in `Fin n → ℝ`): for `1 ≤ p < ∞`
and `u` of class `C¹` near `Icc a b` (`a ≤ b`), the `L^p` norm of `u - ⨍ y in Icc a b, u y` is at
most `2^n (∑ j, (b j - a j)) ∑ i, ‖∂ᵢu‖_{L^p(Icc a b)}`. -/
theorem box_c1_poincare_wirtinger {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    eLpNorm (fun x => u x - ⨍ y in Icc a b, u y) p (volume.restrict (Icc a b)) ≤
      (2 ^ n : ℝ≥0∞) * (∑ j : Fin n, ENNReal.ofReal (b j - a j)) *
        ∑ i : Fin n,
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (volume.restrict (Icc a b)) := by
  let μ : Measure (Fin n → ℝ) := volume.restrict (Icc a b)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let q := p.toReal
  let L : ℝ≥0∞ := ∑ j : Fin n, ENNReal.ofReal (b j - a j)
  let S : ℝ≥0∞ := ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p μ
  have hu_meas : AEStronglyMeasurable (fun x => u x - ⨍ y in Icc a b, u y) μ :=
    ((continuousOn_of_contDiffAt_one hu).sub continuousOn_const).aestronglyMeasurable
      measurableSet_Icc
  have hdu_meas : ∀ i : Fin n,
      AEStronglyMeasurable (fun x => fderiv ℝ u x (Pi.single i 1)) μ := fun i =>
    (continuousOn_partialDeriv_of_contDiffAt_one hu i).aestronglyMeasurable measurableSet_Icc
  have hpow := box_c1_poincare_wirtinger_power hle hu hq
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      ENNReal.ofReal (b i - a i) ^ q *
        (∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i 1)‖ₑ ^ q) ≤ (L * S) ^ q := by
    intro i hi
    have hL : ENNReal.ofReal (b i - a i) ≤ L :=
      Finset.single_le_sum (f := fun j => ENNReal.ofReal (b j - a j))
        (fun _ _ => by positivity) hi
    have hS : eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p μ ≤ S :=
      Finset.single_le_sum
        (f := fun j => eLpNorm (fun x => fderiv ℝ u x (Pi.single j 1)) p μ)
        (fun _ _ => by positivity) hi
    rw [← eLpNorm_rpow_toReal_eq_lintegral hp hp_top (hdu_meas i),
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    exact mul_le_mul (ENNReal.rpow_le_rpow hL hq0.le) (ENNReal.rpow_le_rpow hS hq0.le)
      (by positivity) (by positivity)
  have hsum_le :
      (∑ i : Fin n, ENNReal.ofReal (b i - a i) ^ q *
        ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i 1)‖ₑ ^ q) ≤
        (2 ^ n : ℝ≥0∞) * (L * S) ^ q := by
    calc
      (∑ i : Fin n, ENNReal.ofReal (b i - a i) ^ q *
          ∫⁻ x in Icc a b, ‖fderiv ℝ u x (Pi.single i 1)‖ₑ ^ q) ≤
          ∑ _i : Fin n, (L * S) ^ q := Finset.sum_le_sum hterm
      _ = (n : ℝ≥0∞) * (L * S) ^ q := by simp [nsmul_eq_mul]
      _ ≤ (2 ^ n : ℝ≥0∞) * (L * S) ^ q := by
        refine mul_le_mul_left ?_ _
        norm_cast
        exact n.lt_two_pow_self.le
  have hdim : (2 ^ n : ℝ≥0∞) ^ (q - 1) * (2 ^ n : ℝ≥0∞) = (2 ^ n : ℝ≥0∞) ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, ENNReal.rpow_one]
  have hbound : (∫⁻ x in Icc a b, ‖u x - ⨍ y in Icc a b, u y‖ₑ ^ q) ≤
      ((2 ^ n : ℝ≥0∞) * L * S) ^ q := by
    refine hpow.trans ((mul_le_mul_right hsum_le _).trans_eq ?_)
    rw [← mul_assoc, hdim, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← mul_assoc]
  have h := ENNReal.rpow_le_rpow hbound (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hu_meas]
  exact h

/-- **Poincaré's inequality on a box at `p = ∞`** (the endpoint of `box_c1_poincare_face`): if
`u` is `C¹` near the closed box `Icc a b` (`a ≤ b`) in `Fin (n + 1) → ℝ` with `u = 0` on the
lower `i`-th face `x i = a i`, then `‖u‖_{L^∞(Icc a b)} ≤ (b i - a i) ‖∂ᵢu‖_{L^∞(Icc a b)}`.
A collapsed side makes the left side zero. -/
theorem box_c1_poincare_face_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
    (hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
    eLpNorm u ⊤ (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b i - a i) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤ (volume.restrict (Icc a b)) := by
  by_cases hbox : ∀ j, a j < b j
  · refine BoxEndpoint.eLpNorm_top_restrict_le_of_forall measurableSet_Icc
      (continuousOn_of_contDiffAt_one hu) fun x hx => ?_
    have hy : i.removeNth x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
      ⟨fun j => hx.1 (i.succAbove j), fun j => hx.2 (i.succAbove j)⟩
    have hxi : x i ∈ Icc (a i) (b i) := ⟨hx.1 i, hx.2 i⟩
    have h := BoxEndpoint.enorm_insertNth_sub_le hbox i hu hy hxi ⟨le_rfl, hle i⟩
    rw [hu_face _ hy, sub_zero, Fin.insertNth_self_removeNth] at h
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [abs_of_nonneg (sub_nonneg.mpr hxi.1)]
    linarith [hxi.2]
  · push Not at hbox
    obtain ⟨j, hj⟩ := hbox
    rw [BoxEndpoint.eLpNorm_restrict_Icc_eq_zero_of_le j hj]
    exact zero_le

/-- **Poincaré's inequality on a box for `C¹` functions vanishing on one coordinate face,
`1 ≤ p ≤ ∞`** (Brezis, Proposition 8.13, printed p. 218, applied along the `i`-th coordinate
lines): if `u` is `C¹` near the closed box `Icc a b` (`a ≤ b`) in `Fin (n + 1) → ℝ` with `u = 0`
on the lower `i`-th face `x i = a i`, then
`‖u‖_{L^p(Icc a b)} ≤ (b i - a i) ‖∂ᵢu‖_{L^p(Icc a b)}`. The constant is the same at every `p`;
the case `p = ∞` is `box_c1_poincare_face_top`. -/
theorem box_c1_poincare_face {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
    (hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
    eLpNorm u p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b i - a i) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p (volume.restrict (Icc a b)) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact box_c1_poincare_face_top hle hu i hu_face
  · exact box_c1_poincare_face_of_ne_top hle hp hp_top hu i hu_face

end AnalysisBase.Sobolev
