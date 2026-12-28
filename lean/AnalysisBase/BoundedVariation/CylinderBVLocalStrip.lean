/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVSliceLower
import AnalysisBase.BoundedVariation.CylinderBVDensity
import AnalysisBase.BoundedVariation.CylinderMeasureLimit
import AnalysisBase.BoundedVariation.WithDensityIntegral

/-!
# Time strips of a signed measure on the cylinder

For a measurable set `E` of the cylinder and `h > 0`, the strip kernel
`κ(s,x) = h⁻¹ · |{t ∈ (0, T - h) : t < s ≤ t + h, (t,x) ∈ E}|` satisfies, for a finite signed
measure `τ`,

`∫_0^{T-h} τ((t, t+h] × E_t) dt = ∫ᵛ |{t…}| dτ`

(Tonelli for each Jordan part). Together with the identity of `CylinderTimeSections` this gives

`∫_E D_h u dz = ∫ᵛ κ dτ`,

and the decomposition `τ = τ^s + a dz` gives `∫_E D_h u = ∫_E A_h a + ∫ᵛ κ dτ^s`
(`integral_timeQuot_eq`). This is the identity behind the locality of the absolutely continuous
part of the time derivative for nonnegative functions (`CylinderBVLocal`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Strip

variable {d : ℕ}

/-- The set of pairs `(t, z)` such that `z` lies in the forward strip `(t, t + h] × E_t`, with
`t ∈ (0, T - h)`. -/
def stripSet (T h : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d))) :
    Set (ℝ × (ℝ × UnitAddTorus (Fin d))) :=
  {p | p.1 ∈ Ioo 0 (T - h) ∧ p.1 < p.2.1 ∧ p.2.1 ≤ p.1 + h ∧ (p.1, p.2.2) ∈ E}

theorem measurableSet_stripSet (T h : ℝ) {E : Set (ℝ × UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) : MeasurableSet (stripSet T h E) := by
  have h1 : MeasurableSet {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | p.1 ∈ Ioo 0 (T - h)} :=
    measurable_fst measurableSet_Ioo
  have h2 : MeasurableSet {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | p.1 < p.2.1} :=
    measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
  have h3 : MeasurableSet {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | p.2.1 ≤ p.1 + h} :=
    measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.add_const h)
  have h4 : MeasurableSet {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | (p.1, p.2.2) ∈ E} :=
    hE.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact h1.inter (h2.inter (h3.inter h4))

/-- The `t`-fibre of the strip set is the strip over the section `E_t`. -/
theorem stripSet_fiber (T h t : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d))) (ht : t ∈ Ioo 0 (T - h)) :
    Prod.mk t ⁻¹' stripSet T h E = Ioc t (t + h) ×ˢ (Prod.mk t ⁻¹' E) := by
  ext z
  simp only [stripSet, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioc]
  constructor
  · rintro ⟨-, h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨ht, h1, h2, h3⟩

theorem stripSet_fiber_of_notMem (T h t : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d)))
    (ht : t ∉ Ioo 0 (T - h)) : Prod.mk t ⁻¹' stripSet T h E = ∅ := by
  ext z
  simp only [stripSet, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun hz => ht hz.1

/-- The strip weight: the length of the set of times `t` for which `z` lies in the strip. -/
def stripWeight (T h : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d))) (z : ℝ × UnitAddTorus (Fin d)) :
    ℝ := (volume {t : ℝ | (t, z) ∈ stripSet T h E}).toReal

theorem measurable_stripWeight (T h : ℝ) {E : Set (ℝ × UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) : Measurable (stripWeight T h E) := by
  unfold stripWeight
  exact (measurable_measure_prodMk_right (measurableSet_stripSet T h hE)).ennreal_toReal

theorem stripWeight_nonneg (T h : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d)))
    (z : ℝ × UnitAddTorus (Fin d)) : 0 ≤ stripWeight T h E z := ENNReal.toReal_nonneg

theorem stripFiber_subset (T h : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d)))
    (z : ℝ × UnitAddTorus (Fin d)) : {t : ℝ | (t, z) ∈ stripSet T h E} ⊆ Ico (z.1 - h) z.1 :=
  fun t ht => ⟨by linarith [ht.2.2.1], ht.2.1⟩

theorem volume_stripFiber_lt_top (T h : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d)))
    (z : ℝ × UnitAddTorus (Fin d)) : volume {t : ℝ | (t, z) ∈ stripSet T h E} < ⊤ :=
  lt_of_le_of_lt (measure_mono (stripFiber_subset T h E z))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)

theorem stripWeight_le (T h : ℝ) (hh : 0 ≤ h) (E : Set (ℝ × UnitAddTorus (Fin d)))
    (z : ℝ × UnitAddTorus (Fin d)) : stripWeight T h E z ≤ h := by
  unfold stripWeight
  have hsub := stripFiber_subset T h E z
  have := (ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (measure_mono hsub))
  rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)] at this
  linarith

/-- If the weight at `z` is positive, `z` is within distance `h` of `E`. -/
theorem stripWeight_pos_dist (T h : ℝ) (E : Set (ℝ × UnitAddTorus (Fin d)))
    (z : ℝ × UnitAddTorus (Fin d)) (hz : stripWeight T h E z ≠ 0) :
    ∃ t, t ≤ z.1 ∧ z.1 ≤ t + h ∧ (t, z.2) ∈ E := by
  by_contra hne
  push Not at hne
  apply hz
  unfold stripWeight
  have : {t : ℝ | (t, z) ∈ stripSet T h E} = ∅ := by
    ext t
    simp only [stripSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ht
    exact absurd ht.2.2.2 (fun hE => by
      have := hne t ht.2.1.le ht.2.2.1
      exact this hE)
  rw [this]; simp

/-- **Tonelli for a time strip, finite positive measure.** -/
theorem integral_strip_measure (T h : ℝ) {E : Set (ℝ × UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) (ν : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure ν] :
    ∫ t, (ν (Prod.mk t ⁻¹' stripSet T h E)).toReal =
      ∫ z, stripWeight T h E z ∂ν := by
  have hW := measurableSet_stripSet T h hE
  have h1 : ∫⁻ t, ν (Prod.mk t ⁻¹' stripSet T h E) = (volume.prod ν) (stripSet T h E) :=
    (Measure.prod_apply hW).symm
  have h2 : (volume.prod ν) (stripSet T h E) =
      ∫⁻ z, volume {t : ℝ | (t, z) ∈ stripSet T h E} ∂ν := Measure.prod_apply_symm hW
  rw [integral_toReal (measurable_measure_prodMk_left hW).aemeasurable
    (Eventually.of_forall fun t => measure_lt_top _ _), h1, h2]
  unfold stripWeight
  exact (integral_toReal (measurable_measure_prodMk_right hW).aemeasurable
    (Eventually.of_forall fun z => volume_stripFiber_lt_top T h E z)).symm

theorem integrable_stripWeight (T h : ℝ) (hh : 0 ≤ h) {E : Set (ℝ × UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) (ν : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure ν] :
    Integrable (stripWeight T h E) ν :=
  Integrable.of_bound (measurable_stripWeight T h hE).aestronglyMeasurable h
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (stripWeight_nonneg T h E z)]; exact stripWeight_le T h hh E z)

theorem integrable_strip_fiber (T h : ℝ) {E : Set (ℝ × UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) (ν : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure ν] :
    Integrable (fun t => (ν (Prod.mk t ⁻¹' stripSet T h E)).toReal) volume := by
  have hm : Measurable fun t : ℝ => (ν (Prod.mk t ⁻¹' stripSet T h E)).toReal :=
    (measurable_measure_prodMk_left (measurableSet_stripSet T h hE)).ennreal_toReal
  have hI : Integrable ((Ioo 0 (T - h)).indicator (fun _ => (ν univ).toReal)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  refine hI.mono' hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioo 0 (T - h)
  · rw [indicator_of_mem ht, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  · rw [indicator_of_notMem ht, stripSet_fiber_of_notMem T h t E ht]
    simp

/-- **Tonelli for a time strip, finite signed measure.** -/
theorem integral_strip_signed (T h : ℝ) (hh : 0 ≤ h) {E : Set (ℝ × UnitAddTorus (Fin d))}
    (hE : MeasurableSet E) (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) :
    ∫ t, τ (Prod.mk t ⁻¹' stripSet T h E) = ∫ᵛ z, stripWeight T h E z ∂•τ := by
  obtain ⟨ν₁, ν₂, h₁, h₂, rfl⟩ := exists_jordan τ
  rw [integral_sub_toSignedMeasure ν₁ ν₂ (integrable_stripWeight T h hh hE ν₁)
    (integrable_stripWeight T h hh hE ν₂)]
  have hmf : ∀ t : ℝ, MeasurableSet (Prod.mk t ⁻¹' stripSet T h E) := fun t =>
    measurable_prodMk_left (measurableSet_stripSet T h hE)
  have e : ∀ t : ℝ, (ν₁.toSignedMeasure - ν₂.toSignedMeasure) (Prod.mk t ⁻¹' stripSet T h E) =
      (ν₁ (Prod.mk t ⁻¹' stripSet T h E)).toReal - (ν₂ (Prod.mk t ⁻¹' stripSet T h E)).toReal :=
    fun t => by
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable (hmf t),
      Measure.toSignedMeasure_apply_measurable (hmf t)]
    simp [measureReal_def]
  simp_rw [e]
  rw [integral_sub (integrable_strip_fiber T h hE ν₁) (integrable_strip_fiber T h hE ν₂),
    integral_strip_measure T h hE ν₁, integral_strip_measure T h hE ν₂]

end Strip

section Identity

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- On good times the increment of `u` over `B` is the mass of `τ` on the strip `(t, t+h] × B`. -/
theorem integral_increment_eq_strip
    {N : Set ℝ}
    (hsec : ∀ t ∈ Ioo 0 T, t ∉ N →
      Integrable (fun x => u (t, x)) (torusMeasure d) ∧
      ∀ s ∈ Ioo 0 T, s ∉ N → s ≤ t →
        (torusMeasure d).withDensityᵥ (fun x => u (t, x) - u (s, x)) =
          (τ.restrict (Prod.fst ⁻¹' Ioc s t)).map Prod.snd)
    {t h : ℝ} (ht : 0 < t) (hth : t + h < T) (hh : 0 < h) (htN : t ∉ N) (hthN : t + h ∉ N)
    {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) :
    ∫ x in B, (u (t + h, x) - u (t, x)) ∂torusMeasure d = τ (Ioc t (t + h) ×ˢ B) := by
  have hm2 : t + h ∈ Ioo 0 T := ⟨by linarith, hth⟩
  have hm1 : t ∈ Ioo 0 T := ⟨ht, by linarith⟩
  obtain ⟨hi2, hrest⟩ := hsec (t + h) hm2 hthN
  have hi1 := (hsec t hm1 htN).1
  have heq := hrest t hm1 htN (by linarith)
  have h1 := congrArg (fun m => m B) heq
  have hΔ : Integrable (fun x => u (t + h, x) - u (t, x)) (torusMeasure d) := hi2.sub hi1
  rw [withDensityᵥ_apply hΔ hB, VectorMeasure.map_apply _ measurable_snd hB,
    VectorMeasure.restrict_apply τ (measurable_fst measurableSet_Ioc) (measurable_snd hB)] at h1
  rw [h1]
  congr 1
  ext z
  simp [and_comm]

/-- **The strip identity.** For a measurable set `E`,
`∫_E D_h u dz = h⁻¹ ∫ᵛ (strip weight) dτ`. -/
theorem integral_timeQuot_eq_strip (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) {E : Set (ℝ × UnitAddTorus (Fin d))} (hE : MeasurableSet E)
    {h : ℝ} (hh : 0 < h) :
    ∫ z in E, timeQuot T h u z ∂cylinderMeasure d T =
      h⁻¹ * ∫ᵛ z, stripWeight T h E z ∂•τ := by
  obtain ⟨N, hN, hsec⟩ := section_measure_eq hT hu hτ htime
  have hNc : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ N := by
    rw [ae_iff]; simpa using hN
  have hNc' : ∀ᵐ t ∂(volume : Measure ℝ), t + h ∉ N := by
    rw [ae_iff]
    simp only [not_not]
    have : {t : ℝ | t + h ∈ N} = (fun t => t + h) ⁻¹' N := rfl
    rw [this, measure_preimage_add_right]; exact hN
  have hq := timeQuot_integrable hu hh
  rw [← integral_indicator hE]
  have hfi : Integrable (E.indicator (timeQuot T h u)) (cylinderMeasure d T) := hq.indicator hE
  have hprod : ∫ z, E.indicator (timeQuot T h u) z ∂cylinderMeasure d T =
      ∫ t in Ioo 0 T, ∫ x, E.indicator (timeQuot T h u) (t, x) ∂torusMeasure d := by
    unfold cylinderMeasure at hfi ⊢
    exact integral_prod _ hfi
  rw [hprod]
  have hfib : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∫ x, E.indicator (timeQuot T h u) (t, x) ∂torusMeasure d =
        h⁻¹ * τ (Prod.mk t ⁻¹' stripSet T h E) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hNc,
      ae_restrict_of_ae hNc'] with t ht htN htN'
    have hEt : MeasurableSet (Prod.mk t ⁻¹' E) := measurable_prodMk_left hE
    by_cases ht2 : t < T - h
    · have hmem : t ∈ Ioo 0 (T - h) := ⟨ht.1, ht2⟩
      have hmemx : ∀ x, (t, x) ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
        fun x => ⟨hmem, trivial⟩
      have hind : ∀ x, E.indicator (timeQuot T h u) (t, x) =
          (Prod.mk t ⁻¹' E).indicator (fun x => h⁻¹ * (u (t + h, x) - u (t, x))) x := fun x => by
        by_cases hx : (t, x) ∈ E
        · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk t ⁻¹' E from hx)]
          unfold timeQuot
          rw [indicator_of_mem (hmemx x)]
          simp only
          ring
        · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Prod.mk t ⁻¹' E from hx)]
      simp_rw [hind]
      rw [integral_indicator hEt, integral_const_mul,
        integral_increment_eq_strip hsec ht.1 (by linarith) hh htN htN' hEt,
        stripSet_fiber T h t E hmem]
    · have hnm : t ∉ Ioo 0 (T - h) := fun hh' => ht2 hh'.2
      have hzero : ∀ x, E.indicator (timeQuot T h u) (t, x) = 0 := fun x => by
        have hn : (t, x) ∉ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
          fun hh' => ht2 hh'.1.2
        by_cases hx : (t, x) ∈ E
        · rw [indicator_of_mem hx]; unfold timeQuot; rw [indicator_of_notMem hn]
        · rw [indicator_of_notMem hx]
      simp_rw [hzero]
      rw [stripSet_fiber_of_notMem T h t E hnm]
      simp
  rw [integral_congr_ae hfib, integral_const_mul]
  have hz : ∀ t ∉ Ioo 0 T, h⁻¹ * τ (Prod.mk t ⁻¹' stripSet T h E) = 0 := fun t ht => by
    have hnm : t ∉ Ioo 0 (T - h) := fun hh' => ht ⟨hh'.1, by linarith [hh'.2]⟩
    rw [stripSet_fiber_of_notMem T h t E hnm]; simp
  have hsub : ∫ t in Ioo 0 T, τ (Prod.mk t ⁻¹' stripSet T h E) =
      ∫ t, τ (Prod.mk t ⁻¹' stripSet T h E) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnm : t ∉ Ioo 0 (T - h) := fun hh' => ht ⟨hh'.1, by linarith [hh'.2]⟩
    rw [stripSet_fiber_of_notMem T h t E hnm]; simp
  rw [hsub, integral_strip_signed T h hh.le hE τ]

/-- The forward average of an integrable function is the strip identity for its density measure. -/
theorem integral_timeAvg_eq_strip (hT : 0 < T) {a : ℝ × UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (cylinderMeasure d T)) (ham : Measurable a)
    {E : Set (ℝ × UnitAddTorus (Fin d))} (hE : MeasurableSet E) {h : ℝ} (hh : 0 < h) :
    ∫ z in E, timeAvg T h a z ∂cylinderMeasure d T =
      h⁻¹ * ∫ᵛ z, stripWeight T h E z ∂•((cylinderMeasure d T).withDensityᵥ a) := by
  have hq : Integrable (timeAvg T h a) (cylinderMeasure d T) := integrable_timeAvg hT ha ham hh
  rw [← integral_indicator hE]
  have hfi : Integrable (E.indicator (timeAvg T h a)) (cylinderMeasure d T) := hq.indicator hE
  have hprod : ∫ z, E.indicator (timeAvg T h a) z ∂cylinderMeasure d T =
      ∫ t in Ioo 0 T, ∫ x, E.indicator (timeAvg T h a) (t, x) ∂torusMeasure d := by
    unfold cylinderMeasure at hfi ⊢
    exact integral_prod _ hfi
  rw [hprod]
  have hfib : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∫ x, E.indicator (timeAvg T h a) (t, x) ∂torusMeasure d =
        h⁻¹ * ((cylinderMeasure d T).withDensityᵥ a) (Prod.mk t ⁻¹' stripSet T h E) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hEt : MeasurableSet (Prod.mk t ⁻¹' E) := measurable_prodMk_left hE
    by_cases ht2 : t < T - h
    · have hmem : t ∈ Ioo 0 (T - h) := ⟨ht.1, ht2⟩
      have hmemx : ∀ x, (t, x) ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
        fun x => ⟨hmem, trivial⟩
      have hind : ∀ x, E.indicator (timeAvg T h a) (t, x) =
          (Prod.mk t ⁻¹' E).indicator (fun x => h⁻¹ * ∫ r in Ioc 0 h, a (t + r, x)) x :=
        fun x => by
        by_cases hx : (t, x) ∈ E
        · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk t ⁻¹' E from hx)]
          unfold timeAvg
          rw [indicator_of_mem (hmemx x)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Prod.mk t ⁻¹' E from hx)]
      simp_rw [hind]
      have hR : MeasurableSet (Ioc t (t + h) ×ˢ (Prod.mk t ⁻¹' E)) := measurableSet_Ioc.prod hEt
      rw [integral_indicator hEt, integral_const_mul,
        ← setIntegral_strip_eq ha ht.1 (by linarith) hh hEt, stripSet_fiber T h t E hmem,
        withDensityᵥ_apply ha hR]
    · have hnm : t ∉ Ioo 0 (T - h) := fun hh' => ht2 hh'.2
      have hzero : ∀ x, E.indicator (timeAvg T h a) (t, x) = 0 := fun x => by
        have hn : (t, x) ∉ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
          fun hh' => ht2 hh'.1.2
        by_cases hx : (t, x) ∈ E
        · rw [indicator_of_mem hx]; unfold timeAvg; rw [indicator_of_notMem hn]
        · rw [indicator_of_notMem hx]
      simp_rw [hzero]
      rw [stripSet_fiber_of_notMem T h t E hnm]
      simp
  rw [integral_congr_ae hfib, integral_const_mul]
  have hsub : ∫ t in Ioo 0 T, ((cylinderMeasure d T).withDensityᵥ a)
      (Prod.mk t ⁻¹' stripSet T h E) =
      ∫ t, ((cylinderMeasure d T).withDensityᵥ a) (Prod.mk t ⁻¹' stripSet T h E) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnm : t ∉ Ioo 0 (T - h) := fun hh' => ht ⟨hh'.1, by linarith [hh'.2]⟩
    rw [stripSet_fiber_of_notMem T h t E hnm]; simp
  rw [hsub, integral_strip_signed T h hh.le hE _]

/-- **The identity for a nonnegative singular part.** For every measurable `E`,
`∫_E D_h u = ∫_E A_h a + h⁻¹ ∫ᵛ (strip weight) dτ^s`. -/
theorem integral_timeQuot_eq (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) {E : Set (ℝ × UnitAddTorus (Fin d))} (hE : MeasurableSet E)
    {h : ℝ} (hh : 0 < h) :
    ∫ z in E, timeQuot T h u z ∂cylinderMeasure d T =
      (∫ z in E, timeAvg T h (τ.rnDeriv (cylinderMeasure d T)) z ∂cylinderMeasure d T) +
        h⁻¹ * ∫ᵛ z, stripWeight T h E z ∂•(τ.singularPart (cylinderMeasure d T)) := by
  set μ := cylinderMeasure d T with hμ
  have hai : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have ham : Measurable (τ.rnDeriv μ) := SignedMeasure.measurable_rnDeriv τ μ
  rw [integral_timeQuot_eq_strip hT hu hτ htime hE hh, integral_timeAvg_eq_strip hT hai ham hE hh]
  have hdec := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ)
  have hbd : ∀ z, ‖stripWeight T h E z‖ ≤ h := fun z => by
    rw [Real.norm_of_nonneg (stripWeight_nonneg T h E z)]; exact stripWeight_le T h hh.le E z
  have hm1 : AEStronglyMeasurable (stripWeight T h E) (τ.singularPart μ).variation :=
    (measurable_stripWeight T h hE).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (stripWeight T h E) μ :=
    (measurable_stripWeight T h hE).aestronglyMeasurable
  have i1 : (τ.singularPart μ).Integrable (stripWeight T h E) :=
    integrable_of_bounded_signed _ hm1 (Eventually.of_forall hbd)
  have i2 : (μ.withDensityᵥ (τ.rnDeriv μ)).Integrable (stripWeight T h E) :=
    integrable_withDensityᵥ_bounded hai hm2 (Eventually.of_forall hbd)
  conv_lhs => rw [← hdec]
  rw [VectorMeasure.integral_add_vectorMeasure i1 i2]
  ring

end Identity

end

end AnalysisBase.BoundedVariation
