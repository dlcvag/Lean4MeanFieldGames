/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegralTop
import AnalysisBase.Sobolev.CylinderSmoothing
import AnalysisBase.Sobolev.TorusLipschitz

/-!
# Cylinder Rellich compactness at the infinite exponent

Time smoothing uses the canonical time representative, and spatial translation bounds come
from weak torus slices. Averaging these essential-supremum bounds controls the space-time
smoothing error. Finite nets of the smoothed family on the compact closed cylinder then give
`totallyBounded_valueMap_image_top`, following the smoothing route of `CylinderRellich`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderRepresentative

namespace AnalysisBase.Sobolev

noncomputable section

/-- Almost every spatial slice of an essentially bounded cylinder function has no larger norm. -/
private theorem ae_memLp_slice_top {d : ℕ} {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f ⊤ (cylinderMeasure d T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x => f (t, x)) ⊤ (torusMeasure d) ∧
        eLpNorm (fun x => f (t, x)) ⊤ (torusMeasure d) ≤
          eLpNorm f ⊤ (cylinderMeasure d T) := by
  have hb : ∀ᵐ z ∂cylinderMeasure d T, ‖f z‖ₑ ≤ eLpNorm f ⊤ (cylinderMeasure d T) := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  filter_upwards [(hf.integrable le_top).prod_right_ae, Measure.ae_ae_of_ae_prod hb]
    with t hft hbt
  have hle : eLpNorm (fun x => f (t, x)) ⊤ (torusMeasure d) ≤
      eLpNorm f ⊤ (cylinderMeasure d T) := by
    rw [eLpNorm_exponent_top hft.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound hbt
  exact ⟨hle.trans_lt hf.eLpNorm_lt_top, hle⟩

/-- Spatial cylinder translations at the infinite exponent are controlled by the gradient. -/
theorem eLpNorm_cylinder_space_translate_sub_le_top {d : ℕ} {T : ℝ}
    (u : SobolevGraph d T ⊤) (h : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun z => u.1 none (z.1, z.2 + torusQuotient d h) - u.1 none z)
      ⊤ (cylinderMeasure d T) ≤
        (d : ℝ≥0∞) * ‖h‖ₑ * ∑ i : Fin d,
          eLpNorm (u.1 (some (some i))) ⊤ (cylinderMeasure d T) := by
  let f : ℝ × UnitAddTorus (Fin d) → ℝ := u.1 none
  let g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ := fun i => u.1 (some (some i))
  let a := torusQuotient d h
  let B : ℝ≥0∞ := (d : ℝ≥0∞) * ‖h‖ₑ *
    ∑ i : Fin d, eLpNorm (g i) ⊤ (cylinderMeasure d T)
  have hf : MemLp f ⊤ (cylinderMeasure d T) := Lp.memLp (u.1 none)
  have hg (i : Fin d) : MemLp (g i) ⊤ (cylinderMeasure d T) :=
    Lp.memLp (u.1 (some (some i)))
  have hweak := ((mem_weakGraph_iff u.1).mp u.2).2
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂torusMeasure d, ‖f (t, x + a) - f (t, x)‖ₑ ≤ B := by
    filter_upwards [ae_memLp_slice_top hf,
      ae_all_iff.mpr fun i => ae_memLp_slice_top (hg i),
      ae_all_iff.mpr fun i => ae_hasWeakDeriv_of_hasWeakSpaceDeriv (hweak i)]
      with t hft hgt hwt
    let ut : Torus.W1p d ⊤ := Torus.ofWeakGradient (fun x => f (t, x))
      (fun i x => g i (t, x)) hft.1 (fun i => (hgt i).1) hwt
    let v := Lp.compMeasurePreserving (fun x => x + a)
      (measurePreserving_add_right (torusMeasure d) a) (Torus.value ut) - Torus.value ut
    have hval : Torus.value ut =ᵐ[torusMeasure d] fun x => f (t, x) :=
      MemLp.coeFn_toLp hft.1
    have hv : v =ᵐ[torusMeasure d] fun x => f (t, x + a) - f (t, x) := by
      filter_upwards [Lp.coeFn_sub
        (Lp.compMeasurePreserving (fun x => x + a)
          (measurePreserving_add_right (torusMeasure d) a) (Torus.value ut))
        (Torus.value ut), Lp.coeFn_compMeasurePreserving (Torus.value ut)
        (measurePreserving_add_right (torusMeasure d) a), hval,
        (measurePreserving_add_right (torusMeasure d) a).quasiMeasurePreserving.ae hval]
        with x hsub hcomp hx hxa
      simp only [v, hsub, Pi.sub_apply, hcomp, Function.comp_def, hx, hxa]
    have hnorm : ‖v‖ₑ ≤ (d : ℝ≥0∞) * ‖h‖ₑ * ∑ i : Fin d, ‖Torus.gradient i ut‖ₑ := by
      have hb := ENNReal.ofReal_le_ofReal (norm_torusTranslate_value_sub_le_top ut h)
      rw [ofReal_norm, ENNReal.ofReal_mul
        (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg h)),
        ENNReal.ofReal_mul (Nat.cast_nonneg d),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm] at hb
      simpa only [ENNReal.ofReal_natCast, ofReal_norm] using hb
    have hgrad (i : Fin d) : ‖Torus.gradient i ut‖ₑ ≤
        eLpNorm (g i) ⊤ (cylinderMeasure d T) := by
      change ‖(hgt i).1.toLp (fun x => g i (t, x))‖ₑ ≤ _
      rw [Lp.enorm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hgt i).1)]
      exact (hgt i).2
    have hnormB : ‖v‖ₑ ≤ B :=
      hnorm.trans (mul_le_mul_right (Finset.sum_le_sum fun i _ => hgrad i) _)
    have hpoint : ∀ᵐ x ∂torusMeasure d, ‖v x‖ₑ ≤ ‖v‖ₑ := by
      rw [Lp.enorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
      exact ae_le_eLpNormEssSup
    filter_upwards [hv, hpoint] with x hx hpx
    rw [← hx]
    exact hpx.trans hnormB
  have hmeas : Measurable (fun z : ℝ × UnitAddTorus (Fin d) =>
      f (z.1, z.2 + a) - f z) :=
    ((Lp.stronglyMeasurable (u.1 none)).measurable.comp
      (measurable_fst.prodMk (measurable_snd.add_const a))).sub
      (Lp.stronglyMeasurable (u.1 none)).measurable
  rw [eLpNorm_exponent_top hmeas.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_enorm_bound
    ((Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas.enorm measurable_const)).mpr hslice)

/-- At the infinite exponent, time smoothing error is controlled by the time derivative. -/
theorem eLpNorm_timeSmooth_sub_le_top {d : ℕ} {T θ : ℝ} (hT : 0 < T)
    (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 2) (u : SobolevGraph d T ⊤) :
    eLpNorm (fun z => timeSmooth T (timeKernel T θ hT hθ) (u.1 none) z - u.1 none z)
      ⊤ (cylinderMeasure d T) ≤
        ENNReal.ofReal (2 * θ * T) * eLpNorm (u.1 (some none)) ⊤ (cylinderMeasure d T) := by
  let f : ℝ × UnitAddTorus (Fin d) → ℝ := u.1 none
  let g : ℝ × UnitAddTorus (Fin d) → ℝ := u.1 (some none)
  let R := canonicalRep T f g
  let w := timeKernel T θ hT hθ
  let μT := volume.restrict (Ioo 0 T)
  have hf : MemLp f ⊤ (cylinderMeasure d T) := Lp.memLp (u.1 none)
  have hg : MemLp g ⊤ (cylinderMeasure d T) := Lp.memLp (u.1 (some none))
  have htime : HasWeakTimeDeriv (d := d) (T := T) f g := ((mem_weakGraph_iff u.1).mp u.2).1
  have hR_ae : f =ᵐ[cylinderMeasure d T] R := HasWeakTimeDeriv.ae_eq_canonicalRep hT htime
  have hcongr : (fun z => timeSmooth T w f z - f z) =ᵐ[cylinderMeasure d T]
      fun z => timeSmooth T w R z - R z := by
    filter_upwards [timeSmooth_congr_ae w hR_ae, hR_ae] with z hz1 hz2
    rw [hz1, hz2]
  have hmeas : AEStronglyMeasurable (fun z => timeSmooth T w f z - f z)
      (cylinderMeasure d T) :=
    (aestronglyMeasurable_timeSmooth (continuous_timeKernel hT hθ) htime.1).sub
      hf.aestronglyMeasurable
  have hgbound : ∀ᵐ z ∂cylinderMeasure d T,
      ‖g z‖ₑ ≤ eLpNorm g ⊤ (cylinderMeasure d T) := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hgslice : ∀ᵐ x ∂torusMeasure d, ∀ᵐ r ∂μT,
      ‖g (r, x)‖ₑ ≤ eLpNorm g ⊤ (cylinderMeasure d T) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgbound)
  rw [eLpNorm_exponent_top hmeas]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [hcongr,
    Measure.quasiMeasurePreserving_snd.ae (ae_intervalIntegrable_of_integrable hT.le htime.2.1),
    Measure.quasiMeasurePreserving_snd.ae hgslice,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with z hz hgx hgb ht
  rw [hz]
  have hvol : μT (Icc (z.1 - θ * T) (z.1 + θ * T)) ≤ ENNReal.ofReal (2 * θ * T) := by
    refine (Measure.restrict_apply_le _ _).trans ?_
    rw [Real.volume_Icc]
    ring_nf
    exact le_rfl
  calc
    _ ≤ ∫⁻ r in Icc (z.1 - θ * T) (z.1 + θ * T), ‖g (r, z.2)‖ₑ ∂μT :=
      norm_timeSmooth_canonicalRep_sub_le hT hθ hθ_le ht hgx.1 hgx.2
    _ ≤ ∫⁻ _ in Icc (z.1 - θ * T) (z.1 + θ * T),
        eLpNorm g ⊤ (cylinderMeasure d T) ∂μT :=
      lintegral_mono_ae (ae_restrict_of_ae hgb)
    _ = eLpNorm g ⊤ (cylinderMeasure d T) * μT (Icc (z.1 - θ * T) (z.1 + θ * T)) :=
      setLIntegral_const _ _
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_left hvol _

/-- Space-time smoothing at the infinite exponent has the sum of the time and space errors. -/
theorem eLpNorm_spaceTimeSmooth_sub_le_top {d : ℕ} {T : ℝ}
    {w : ℝ → ℝ → ℝ} (hw : Continuous (Function.uncurry w))
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (hκ_nn : ∀ y, 0 ≤ κ y) (hκ_one : ∫ y, κ y ∂torusMeasure d = 1)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f ⊤ (cylinderMeasure d T))
    {E_t E_x : ℝ≥0∞} (hEt : E_t ≠ ⊤)
    (htime_err : eLpNorm (fun z => timeSmooth T w f z - f z) ⊤ (cylinderMeasure d T) ≤ E_t)
    (hspace_err : ∀ y, κ y ≠ 0 →
      eLpNorm (fun z => f (z.1, z.2 + y) - f z) ⊤ (cylinderMeasure d T) ≤ E_x) :
    eLpNorm (fun z => spaceTimeSmooth T w κ f z - f z) ⊤ (cylinderMeasure d T) ≤ E_t + E_x := by
  have hf_int : Integrable f (cylinderMeasure d T) := hf.integrable le_top
  have htf_meas : AEStronglyMeasurable (timeSmooth T w f) (cylinderMeasure d T) :=
    aestronglyMeasurable_timeSmooth hw hf_int
  have htf_sub_mem : MemLp (fun z => timeSmooth T w f z - f z) ⊤ (cylinderMeasure d T) :=
    htime_err.trans_lt (lt_top_iff_ne_top.mpr hEt)
  have htf_mem : MemLp (timeSmooth T w f) ⊤ (cylinderMeasure d T) :=
    (htf_sub_mem.add hf).ae_eq (Eventually.of_forall fun z => sub_add_cancel _ _)
  have htf_int : Integrable (timeSmooth T w f) (cylinderMeasure d T) := htf_mem.integrable le_top
  let tf' := htf_meas.mk (timeSmooth T w f); let f' := hf.aestronglyMeasurable.mk f
  have htf'_meas : Measurable tf' := htf_meas.stronglyMeasurable_mk.measurable
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have htf'_ae : timeSmooth T w f =ᵐ[cylinderMeasure d T] tf' := htf_meas.ae_eq_mk
  have hf'_ae : f =ᵐ[cylinderMeasure d T] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hκ_int : Integrable κ (torusMeasure d) :=
    hκ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rcases isCompact_univ.exists_bound_of_continuousOn hκ.continuousOn with ⟨Cκ, hCκ⟩
  have hpt : ∀ᵐ z ∂cylinderMeasure d T,
      ‖spaceTimeSmooth T w κ f z - f z‖ₑ ≤
        ∫⁻ y, ENNReal.ofReal (κ y) * ‖tf' (z.1, z.2 + y) - f' z‖ₑ ∂torusMeasure d := by
    filter_upwards [hf'_ae,
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod htf'_ae),
      Measure.quasiMeasurePreserving_fst.ae htf_int.prod_right_ae] with z hfz htfz htf_int_z
    have h_eq_y : ∀ᵐ y ∂torusMeasure d, timeSmooth T w f (z.1, z.2 + y) = tf' (z.1, z.2 + y) :=
      (measurePreserving_add_left (torusMeasure d) z.2).quasiMeasurePreserving.ae htfz
    have htf'_y_int : Integrable (fun y => tf' (z.1, z.2 + y)) (torusMeasure d) :=
      (((memLp_one_iff_integrable.mpr htf_int_z).comp_measurePreserving
        (measurePreserving_add_left (torusMeasure d) z.2)).integrable le_rfl).congr h_eq_y
    have h1 : Integrable (fun y => κ y * tf' (z.1, z.2 + y)) (torusMeasure d) :=
      htf'_y_int.bdd_mul (c := Cκ) hκ.aestronglyMeasurable
        (Eventually.of_forall fun y => hCκ y (mem_univ _))
    have h2 : Integrable (fun y => κ y * f' z) (torusMeasure d) := hκ_int.mul_const (f' z)
    have h_st : spaceTimeSmooth T w κ f z = ∫ y, κ y * tf' (z.1, z.2 + y) ∂torusMeasure d := by
      rw [spaceTimeSmooth_eq_torus_integral hw hκ hf_int z]
      refine integral_congr_ae ?_; filter_upwards [h_eq_y] with y hy; rw [hy]
    have h_fz : f z = ∫ y, κ y * f' z ∂torusMeasure d := by
      rw [hfz, integral_mul_const, hκ_one, one_mul]
    have h_sub : spaceTimeSmooth T w κ f z - f z =
        ∫ y, κ y * (tf' (z.1, z.2 + y) - f' z) ∂torusMeasure d := by
      rw [h_st, h_fz, ← integral_sub h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [h_sub]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Real.enorm_of_nonneg (hκ_nn y)]
  let G : (ℝ × UnitAddTorus (Fin d)) → UnitAddTorus (Fin d) → ℝ≥0∞ :=
    fun z y => ENNReal.ofReal (κ y) * ‖tf' (z.1, z.2 + y) - f' z‖ₑ
  have hG_meas : Measurable (Function.uncurry G) := by
    refine ((ENNReal.measurable_ofReal.comp hκ.measurable).comp measurable_snd).mul ?_
    exact ((htf'_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))).sub
      (hf'_meas.comp measurable_fst)).enorm
  have h_inner (y : UnitAddTorus (Fin d)) :
      eLpNorm (fun z => G z y) ⊤ (cylinderMeasure d T) ≤
        ENNReal.ofReal (κ y) * (E_t + E_x) := by
    have hΔ_meas : Measurable (fun z : ℝ × UnitAddTorus (Fin d) =>
        tf' (z.1, z.2 + y) - f' z) :=
      (htf'_meas.comp (measurable_fst.prodMk (measurable_snd.add_const y))).sub hf'_meas
    change eLpNorm (fun z => ENNReal.ofReal (κ y) *
      ‖tf' (z.1, z.2 + y) - f' z‖ₑ) ⊤ (cylinderMeasure d T) ≤ _
    rw [eLpNorm_const_mul_ennreal hΔ_meas.enorm.aestronglyMeasurable,
      eLpNorm_enorm _ hΔ_meas.aestronglyMeasurable]
    by_cases hκy : κ y = 0
    · simp [hκy]
    · apply mul_le_mul_right
      have hmp_y : MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + y))
          (cylinderMeasure d T) (cylinderMeasure d T) :=
        (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
          (measurePreserving_add_right (torusMeasure d) y)
      have h_ae : (fun z => tf' (z.1, z.2 + y) - f' z) =ᵐ[cylinderMeasure d T]
          (fun z => timeSmooth T w f (z.1, z.2 + y) - f (z.1, z.2 + y)) +
            (fun z => f (z.1, z.2 + y) - f z) := by
        filter_upwards [hmp_y.quasiMeasurePreserving.ae_eq_comp htf'_ae, hf'_ae] with z hz1 hz2
        change timeSmooth T w f (z.1, z.2 + y) = tf' (z.1, z.2 + y) at hz1
        change tf' (z.1, z.2 + y) - f' z =
          (timeSmooth T w f (z.1, z.2 + y) - f (z.1, z.2 + y)) + (f (z.1, z.2 + y) - f z)
        rw [← hz1, ← hz2]; ring
      rw [eLpNorm_congr_ae h_ae]
      refine (eLpNorm_add_le le_top).trans (add_le_add ?_ (hspace_err y hκy))
      have hcomp := eLpNorm_comp_measurePreserving
        (p := ⊤) (htf_meas.sub hf.aestronglyMeasurable) hmp_y
      exact hcomp.le.trans htime_err
  have h_sub_meas : AEStronglyMeasurable
      (fun z => spaceTimeSmooth T w κ f z - f z) (cylinderMeasure d T) :=
    (aestronglyMeasurable_spaceTimeSmooth hw hκ hf_int).sub hf.aestronglyMeasurable
  have hstep : eLpNorm (fun z => spaceTimeSmooth T w κ f z - f z) ⊤
      (cylinderMeasure d T) ≤
        eLpNorm (fun z => ∫⁻ y, G z y ∂torusMeasure d) ⊤ (cylinderMeasure d T) := by
    apply eLpNorm_mono_enorm_ae h_sub_meas
    simpa only [enorm_eq_self] using hpt
  refine (hstep.trans (AnalysisBase.Lp.eLpNorm_lintegral_le le_top hG_meas)).trans
    ((lintegral_mono h_inner).trans_eq ?_)
  rw [lintegral_mul_const _ (hκ.measurable.ennreal_ofReal),
    ← ofReal_integral_eq_lintegral_ofReal hκ_int (Eventually.of_forall hκ_nn),
    hκ_one, ENNReal.ofReal_one, one_mul]

/-- Values of bounded cylinder Sobolev families are totally bounded at the infinite exponent. -/
theorem totallyBounded_valueMap_image_top {d : ℕ} {T : ℝ} (hT : 0 < T)
    {s : Set (SobolevGraph d T ⊤)} (hs : Bornology.IsBounded s) :
    TotallyBounded (valueMap d T ⊤ '' s) := by
  have hp : (1 : ℝ≥0∞) ≤ ⊤ := le_top; obtain ⟨R, hR0, hR⟩ := hs.exists_pos_norm_le
  have h_eLp_le (u : SobolevGraph d T ⊤) (hu : u ∈ s) (k : Option (Option (Fin d))) :
      eLpNorm (u.1 k) ⊤ (cylinderMeasure d T) ≤ ENNReal.ofReal R := by
    have h1 : ‖u.1 k‖ ≤ R := (norm_le_pi_norm u.1 k).trans (hR u hu)
    rw [Lp.norm_def] at h1; rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u.1 k))]
    exact ENNReal.ofReal_le_ofReal h1
  rw [Metric.totallyBounded_iff]; intro ε hε
  let ε' : ℝ := ε / 6; have hε'_pos : 0 < ε' := by positivity
  let θ : ℝ := min (1 / 2) (ε' / (2 * T * (R + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  let w := timeKernel T θ hT hθ_pos
  have hw_cont : Continuous (Function.uncurry w) := continuous_timeKernel hT hθ_pos
  have htime_u (u : SobolevGraph d T ⊤) (hu : u ∈ s) :
      eLpNorm (fun z => timeSmooth T w (u.1 none) z - u.1 none z) ⊤ (cylinderMeasure d T) ≤
        ENNReal.ofReal ε' := by
    refine (eLpNorm_timeSmooth_sub_le_top hT hθ_pos hθ_le u).trans ?_
    refine (mul_le_mul_right (h_eLp_le u hu (some none)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have hθ_bound : θ ≤ ε' / (2 * T * (R + 1)) := min_le_right _ _
    have h1 : 2 * θ * T * R ≤ 2 * (ε' / (2 * T * (R + 1))) * T * R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_bound zero_le_two) hT.le) hR0.le
    have h2 : 2 * (ε' / (2 * T * (R + 1))) * T * R ≤ ε' := by
      rw [show 2 * (ε' / (2 * T * (R + 1))) * T * R =
        ε' * ((2 * T * R) / (2 * T * (R + 1))) by ring]
      have hle1 : (2 * T * R) / (2 * T * (R + 1)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith)
      nlinarith
    exact h1.trans h2
  let δ_x : ℝ := ε' / (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)))
  have hδ_x_pos : 0 < δ_x := by positivity
  have h_nhds : torusQuotient d '' Metric.ball 0 δ_x ∈ 𝓝 (0 : UnitAddTorus (Fin d)) := by
    have h0 : torusQuotient d (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
      ext i; change ((0 : ℝ) : UnitAddCircle) = 0; rfl
    rw [← h0, ← (TorusDensity.torusQuotient_isOpenQuotientMap d).map_nhds_eq 0]
    exact Filter.image_mem_map (Metric.ball_mem_nhds 0 hδ_x_pos)
  obtain ⟨κ, hκ_cont, hκ_nn, hκ_one, hκ_supp⟩ := exists_torus_kernel h_nhds
  have hspace_u (u : SobolevGraph d T ⊤) (hu : u ∈ s) (y : UnitAddTorus (Fin d)) (hκy : κ y ≠ 0) :
      eLpNorm (fun z => u.1 none (z.1, z.2 + y) - u.1 none z) ⊤ (cylinderMeasure d T) ≤
        ENNReal.ofReal ε' := by
    obtain ⟨h, hh_ball, rfl⟩ := hκ_supp y hκy
    rw [Metric.mem_ball, dist_zero_right] at hh_ball
    refine (eLpNorm_cylinder_space_translate_sub_le_top u h).trans ?_
    have hsum_le : (∑ i : Fin d, eLpNorm (u.1 (some (some i))) ⊤ (cylinderMeasure d T)) ≤
        (d : ℝ≥0∞) * ENNReal.ofReal R := by
      refine (Finset.sum_le_sum fun i _ => h_eLp_le u hu (some (some i))).trans_eq ?_
      simp [nsmul_eq_mul]
    refine (mul_le_mul_right hsum_le _).trans ?_
    have h_enorm : ‖h‖ₑ ≤ ENNReal.ofReal δ_x := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hh_ball.le
    refine (mul_le_mul_left (mul_le_mul_right h_enorm (d : ℝ≥0∞)) _).trans ?_
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd1 : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have hR1 : R ≤ R + 1 := by linarith
    have hprod : (d : ℝ) * δ_x * ((d : ℝ) * R) ≤
        ((d : ℝ) + 1) * δ_x * (((d : ℝ) + 1) * (R + 1)) := by
      have : (d : ℝ) * R ≤ ((d : ℝ) + 1) * (R + 1) :=
        mul_le_mul hd1 hR1 hR0.le (by positivity)
      have : (d : ℝ) * δ_x ≤ ((d : ℝ) + 1) * δ_x :=
        mul_le_mul_of_nonneg_right hd1 hδ_x_pos.le
      exact mul_le_mul this ‹(d : ℝ) * R ≤ ((d : ℝ) + 1) * (R + 1)› (by positivity) (by positivity)
    refine hprod.trans_eq ?_; dsimp [δ_x]
    have hne : ((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)) ≠ 0 := by positivity
    calc
      ((d : ℝ) + 1) * (ε' / (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)))) *
          (((d : ℝ) + 1) * (R + 1))
          = (ε' / (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1)))) *
              (((d : ℝ) + 1) * (((d : ℝ) + 1) * (R + 1))) := by ring
      _ = ε' := div_mul_cancel₀ ε' hne
  have hst_u (u : SobolevGraph d T ⊤) (hu : u ∈ s) :
      eLpNorm (fun z => spaceTimeSmooth T w κ (u.1 none) z - u.1 none z)
        ⊤ (cylinderMeasure d T) ≤ ENNReal.ofReal (2 * ε') := by
    refine (eLpNorm_spaceTimeSmooth_sub_le_top hw_cont hκ_cont hκ_nn hκ_one
      (Lp.memLp (u.1 none)) ENNReal.ofReal_ne_top (htime_u u hu) (hspace_u u hu)).trans_eq ?_
    rw [← ENNReal.ofReal_add hε'_pos.le hε'_pos.le, two_mul]
  obtain ⟨F, hF_sub, hF_finite, hF_net⟩ :=
    exists_finite_net_spaceTimeSmooth hw_cont hκ_cont hs hε'_pos
  refine ⟨valueMap d T ⊤ '' F, hF_finite.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; obtain ⟨v, hvF, h_uv⟩ := hF_net u hu; have hv_s : v ∈ s := hF_sub hvF
  refine Set.mem_iUnion₂.mpr ⟨valueMap d T ⊤ v, ⟨v, hvF, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Lp.norm_def]
  have h_sub_ae : ⇑(valueMap d T ⊤ u - valueMap d T ⊤ v) =ᵐ[cylinderMeasure d T]
      fun z => u.1 none z - v.1 none z := Lp.coeFn_sub (u.1 none) (v.1 none)
  rw [eLpNorm_congr_ae h_sub_ae]
  let gu := spaceTimeSmooth T w κ (u.1 none); let gv := spaceTimeSmooth T w κ (v.1 none)
  have h_decomp : (fun z => u.1 none z - v.1 none z) =
      ((fun z => u.1 none z - gu z) + (fun z => gu z - gv z)) +
        (fun z => gv z - v.1 none z) := by ext z; simp only [Pi.add_apply]; ring
  have h_u_gu : eLpNorm (fun z => u.1 none z - gu z) ⊤ (cylinderMeasure d T) ≤
      ENNReal.ofReal (2 * ε') := by
    have h_neg : (fun z => u.1 none z - gu z) = -(fun z => gu z - u.1 none z) := by
      ext z; exact (neg_sub _ _).symm
    rw [h_neg, eLpNorm_neg]; exact hst_u u hu
  have h_total : eLpNorm (fun z => u.1 none z - v.1 none z) ⊤ (cylinderMeasure d T) ≤
      ENNReal.ofReal (5 * ε') := by
    rw [h_decomp]
    refine ((eLpNorm_add_le hp).trans (add_le_add (eLpNorm_add_le hp) le_rfl)).trans ?_
    refine (add_le_add (add_le_add h_u_gu h_uv) (hst_u v hv_s)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) hε'_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_total
  rw [ENNReal.toReal_ofReal (by positivity)] at h_toReal
  have h5 : 5 * ε' < ε := by dsimp [ε']; linarith
  exact h_toReal.trans_lt h5

end

end AnalysisBase.Sobolev
