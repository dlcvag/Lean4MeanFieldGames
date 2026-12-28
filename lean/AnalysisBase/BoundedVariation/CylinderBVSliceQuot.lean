/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic
import AnalysisBase.BoundedVariation.CylinderMeasureLimit

/-!
# Forward time difference quotients on the periodic cylinder

For `u` on the cylinder `(0,T) × 𝕋ᵈ` and `h > 0` the forward difference quotient
`timeQuot T h u (t,x) = (u (t+h,x) - u (t,x)) / h`, extended by zero for `t ∉ (0, T - h)`.

* `AnalysisBase.BoundedVariation.timeQuot_integrable`: the quotient of an integrable function is
  integrable.
* `AnalysisBase.BoundedVariation.tendsto_integral_timeQuot_mul`: against a periodic `C¹` test
  vanishing on both time faces, `∫ φ D_h u → -∫ u ∂ₜφ` as `h → 0⁺`. This is how a weak time
  derivative is the limit of difference quotients.

These definitions are new and need the owner's approval before they are used by a challenge.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Setup

variable {d : ℕ} {T : ℝ}

/-- The product of Lebesgue measure and the torus measure, with no time restriction. -/
abbrev bulkMeasure (d : ℕ) : Measure (ℝ × UnitAddTorus (Fin d)) :=
  (volume : Measure ℝ).prod (torusMeasure d)

theorem cylinderMeasure_eq_restrict (d : ℕ) (T : ℝ) :
    cylinderMeasure d T =
      (bulkMeasure d).restrict (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) := by
  unfold cylinderMeasure bulkMeasure
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- The time translation `(t,x) ↦ (t + h, x)` as a measurable equivalence. -/
def timeShiftEquiv (d : ℕ) (h : ℝ) :
    (ℝ × UnitAddTorus (Fin d)) ≃ᵐ (ℝ × UnitAddTorus (Fin d)) :=
  (MeasurableEquiv.addRight h).prodCongr (MeasurableEquiv.refl _)

theorem timeShiftEquiv_apply (h : ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    timeShiftEquiv d h z = (z.1 + h, z.2) := rfl

theorem timeShift_measurePreserving (d : ℕ) (h : ℝ) :
    MeasurePreserving (timeShiftEquiv d h) (bulkMeasure d) (bulkMeasure d) :=
  (measurePreserving_add_right (volume : Measure ℝ) h).prod (MeasurePreserving.id _)

/-- The forward difference quotient, extended by zero outside `(0, T - h) × 𝕋ᵈ`. -/
def timeQuot (T h : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
    (fun z => (u (z.1 + h, z.2) - u z) / h)

theorem timeShift_preimage_Ioo (h a b : ℝ) :
    timeShiftEquiv d h ⁻¹' (Ioo (a + h) (b + h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) =
      Ioo a b ×ˢ univ := by
  ext z
  simp [timeShiftEquiv_apply, mem_prod, mem_Ioo]

/-- A set integral over a time slab, translated. -/
theorem setIntegral_shift {F : ℝ × UnitAddTorus (Fin d) → ℝ} (h a b : ℝ) :
    ∫ z in Ioo a b ×ˢ (univ : Set (UnitAddTorus (Fin d))), F (z.1 + h, z.2) ∂bulkMeasure d =
      ∫ z in Ioo (a + h) (b + h) ×ˢ (univ : Set (UnitAddTorus (Fin d))), F z ∂bulkMeasure d := by
  have hmp := timeShift_measurePreserving d h
  have := hmp.setIntegral_preimage_emb (timeShiftEquiv d h).measurableEmbedding F
    (Ioo (a + h) (b + h) ×ˢ (univ : Set (UnitAddTorus (Fin d))))
  rw [timeShift_preimage_Ioo] at this
  exact this

theorem integrableOn_shift {F : ℝ × UnitAddTorus (Fin d) → ℝ} (h a b : ℝ)
    (hF : IntegrableOn F (Ioo (a + h) (b + h) ×ˢ (univ : Set (UnitAddTorus (Fin d))))
      (bulkMeasure d)) :
    IntegrableOn (fun z => F (z.1 + h, z.2)) (Ioo a b ×ˢ (univ : Set (UnitAddTorus (Fin d))))
      (bulkMeasure d) := by
  have hmp := timeShift_measurePreserving d h
  have := (hmp.integrableOn_comp_preimage (timeShiftEquiv d h).measurableEmbedding
    (f := F) (s := Ioo (a + h) (b + h) ×ˢ (univ : Set (UnitAddTorus (Fin d))))).mpr hF
  rwa [timeShift_preimage_Ioo] at this

theorem integrableOn_of_integrable_cylinder {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : Integrable u (cylinderMeasure d T)) :
    IntegrableOn u (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) (bulkMeasure d) := by
  rwa [cylinderMeasure_eq_restrict] at hu

/-- The difference quotient of an integrable function is integrable. -/
theorem timeQuot_integrable {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : Integrable u (cylinderMeasure d T)) {h : ℝ} (hh : 0 < h) :
    Integrable (timeQuot T h u) (cylinderMeasure d T) := by
  have huS := integrableOn_of_integrable_cylinder hu
  have hsub : Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) ⊆
      Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) subset_rfl
  have hsub2 : Ioo (0 + h) (T - h + h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) ⊆
      Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl
  have h1 := integrableOn_shift (F := u) h 0 (T - h) (huS.mono_set hsub2)
  have h2 := huS.mono_set hsub
  have h3 : IntegrableOn (fun z => (u (z.1 + h, z.2) - u z) / h)
      (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) (bulkMeasure d) :=
    (h1.sub h2).div_const h
  unfold timeQuot
  rw [cylinderMeasure_eq_restrict, integrable_indicator_iff (measurableSet_Ioo.prod
    MeasurableSet.univ)]
  rw [IntegrableOn, Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
    inter_eq_left.mpr hsub]
  exact h3

end Setup

section Pairing

variable {d : ℕ} {T : ℝ}

/-- A periodic test has a bounded time derivative on the closed time interval. -/
theorem exists_bound_timeDeriv (φ : C1PeriodicTest d) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ × UnitAddTorus (Fin d), w.1 ∈ Icc 0 T → ‖φ.timeDeriv w‖ ≤ M := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact : IsCompact ((WithLp.toLp 2) '' K) :=
    hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ φ p (1, 0)) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hcompact).bddAbove_image
    hcont.norm.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun w hw => ?_⟩
  refine le_trans ?_ (le_max_left _ _)
  apply hM
  refine ⟨cylinderSection d w, ⟨hw, ?_⟩, rfl⟩
  refine ⟨WithLp.ofLp (torusSection d w.2), ?_, rfl⟩
  exact fun i _ => ⟨(torusSection_mem_cell d w.2 i).1.le, (torusSection_mem_cell d w.2 i).2⟩

theorem hasDerivAt_toCylinder_time (φ : C1PeriodicTest d) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    HasDerivAt (fun s => φ.toCylinder (s, x)) (φ.timeDeriv (t, x)) t := by
  have hd : DifferentiableAt ℝ φ (t, torusSection d x) :=
    (φ.contDiff.differentiable (by simp)) _
  have h1 : HasDerivAt (fun s : ℝ => (s, torusSection d x))
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt t h1
  exact h2

/-- Mean value bound for a periodic test in time. -/
theorem abs_toCylinder_sub_le (φ : C1PeriodicTest d) (T : ℝ) {M : ℝ}
    (hM : ∀ w : ℝ × UnitAddTorus (Fin d), w.1 ∈ Icc 0 T → ‖φ.timeDeriv w‖ ≤ M)
    (x : UnitAddTorus (Fin d)) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |φ.toCylinder (t, x) - φ.toCylinder (s, x)| ≤ M * |t - s| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun r => φ.toCylinder (r, x))
    (s := Icc 0 T) (C := M)
    (fun r _ => (hasDerivAt_toCylinder_time φ r x).differentiableAt)
    (fun r hr => by rw [(hasDerivAt_toCylinder_time φ r x).deriv]; exact hM (r, x) hr)
    (convex_Icc 0 T) hs ht
  simpa [Real.norm_eq_abs] using this

/-- The kernel that moves the difference quotient onto the test. -/
def pairKernel (T h : ℝ) (φ : C1PeriodicTest d) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => (Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
      (fun z => φ.toCylinder (z.1 - h, z.2) / h) z -
    (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
      (fun z => φ.toCylinder z / h) z

theorem integrableOn_bdd_mul {u : ℝ × UnitAddTorus (Fin d) → ℝ} {A : Set (ℝ × UnitAddTorus (Fin d))}
    (hA : MeasurableSet A) (hu : IntegrableOn u A (bulkMeasure d))
    {G : ℝ × UnitAddTorus (Fin d) → ℝ} (hG : AEStronglyMeasurable G ((bulkMeasure d).restrict A))
    {C : ℝ} (hC : ∀ z ∈ A, ‖G z‖ ≤ C) :
    IntegrableOn (fun z => G z * u z) A (bulkMeasure d) :=
  Integrable.bdd_mul hu hG ((ae_restrict_iff' hA).mpr (Eventually.of_forall hC))

theorem continuous_toCylinder' (φ : C1PeriodicTest d) : Continuous φ.toCylinder :=
  continuous_toCylinder φ

/-- Moving the difference quotient onto the test. -/
theorem integral_mul_timeQuot (hT : 0 < T) {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : Integrable u (cylinderMeasure d T)) (φ : C1PeriodicTest d) {h : ℝ}
    (hh : 0 < h) (hhT : h < T) :
    ∫ z, φ.toCylinder z * timeQuot T h u z ∂cylinderMeasure d T =
      ∫ z, u z * pairKernel T h φ z ∂cylinderMeasure d T := by
  obtain ⟨M₁, hM₁⟩ := exists_bound_toCylinder φ T
  have huS := integrableOn_of_integrable_cylinder hu
  have hmS : MeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hmB : MeasurableSet (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hmA : MeasurableSet (Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hBS : Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) ⊆
      Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) subset_rfl
  have hAS : Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))) ⊆
      Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    prod_mono (Ioo_subset_Ioo hh.le le_rfl) subset_rfl
  have hφc := continuous_toCylinder' φ
  -- integrability of the pieces
  have iB : IntegrableOn (fun z => φ.toCylinder z / h * u z)
      (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) (bulkMeasure d) := by
    refine integrableOn_bdd_mul hmB (huS.mono_set hBS)
      ((hφc.measurable.div_const h).aestronglyMeasurable) (C := |M₁| / h) fun z hz => ?_
    have hz1 : z.1 ∈ Icc 0 T := ⟨hz.1.1.le, (hz.1.2.trans (by linarith)).le⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right ((hM₁ z hz1).trans (le_abs_self _) |> fun h' => by
      simpa [Real.norm_eq_abs] using h') hh.le
  have iA : IntegrableOn (fun z => φ.toCylinder (z.1 - h, z.2) / h * u z)
      (Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) (bulkMeasure d) := by
    refine integrableOn_bdd_mul hmA (huS.mono_set hAS)
      (((hφc.measurable.comp ((measurable_fst.sub_const h).prodMk
        measurable_snd)).div_const h).aestronglyMeasurable) (C := |M₁| / h) fun z hz => ?_
    have hz1 : (z.1 - h, z.2).1 ∈ Icc 0 T :=
      ⟨by show (0:ℝ) ≤ z.1 - h; linarith [hz.1.1], by show z.1 - h ≤ T; linarith [hz.1.2]⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right ((hM₁ _ hz1).trans (le_abs_self _) |> fun h' => by
      simpa [Real.norm_eq_abs] using h') hh.le
  -- shifted piece
  have iShift : IntegrableOn (fun z => φ.toCylinder z / h * u (z.1 + h, z.2))
      (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) (bulkMeasure d) := by
    have := integrableOn_shift (F := fun z' => φ.toCylinder (z'.1 - h, z'.2) / h * u z') h 0 (T - h)
      (by simpa using iA)
    refine this.congr_fun (fun z _ => ?_) hmB
    simp only [add_sub_cancel_right]
  have hShiftEq : ∫ z in Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))),
      φ.toCylinder z / h * u (z.1 + h, z.2) ∂bulkMeasure d =
      ∫ z in Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        φ.toCylinder (z.1 - h, z.2) / h * u z ∂bulkMeasure d := by
    have := setIntegral_shift (F := fun z' => φ.toCylinder (z'.1 - h, z'.2) / h * u z') h 0 (T - h)
    simp only [add_sub_cancel_right, zero_add, sub_add_cancel] at this
    exact this
  -- left side
  have hLfun : (fun z => φ.toCylinder z * timeQuot T h u z) =
      (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
        (fun z => φ.toCylinder z / h * u (z.1 + h, z.2) - φ.toCylinder z / h * u z) := by
    funext z
    unfold timeQuot
    by_cases hz : z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))
    · simp only [hz, indicator_of_mem]; ring
    · simp [hz]
  have hL : ∫ z, φ.toCylinder z * timeQuot T h u z ∂cylinderMeasure d T =
      (∫ z in Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        φ.toCylinder (z.1 - h, z.2) / h * u z ∂bulkMeasure d) -
      ∫ z in Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        φ.toCylinder z / h * u z ∂bulkMeasure d := by
    rw [cylinderMeasure_eq_restrict, hLfun, setIntegral_indicator hmB,
      inter_eq_right.mpr hBS, integral_sub iShift iB, hShiftEq]
  -- right side
  have hRfun : (fun z => u z * pairKernel T h φ z) =
      fun z => (Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
        (fun z => φ.toCylinder (z.1 - h, z.2) / h * u z) z -
      (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
        (fun z => φ.toCylinder z / h * u z) z := by
    funext z
    unfold pairKernel
    by_cases hA : z ∈ Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))) <;>
    by_cases hB : z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) <;>
    simp [hA, hB] <;> ring
  have hR : ∫ z, u z * pairKernel T h φ z ∂cylinderMeasure d T =
      (∫ z in Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        φ.toCylinder (z.1 - h, z.2) / h * u z ∂bulkMeasure d) -
      ∫ z in Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        φ.toCylinder z / h * u z ∂bulkMeasure d := by
    rw [cylinderMeasure_eq_restrict, hRfun]
    have iA' : Integrable ((Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
        (fun z => φ.toCylinder (z.1 - h, z.2) / h * u z)) ((bulkMeasure d).restrict
          (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) := by
      rw [integrable_indicator_iff hmA, IntegrableOn,
        Measure.restrict_restrict hmA, inter_eq_left.mpr hAS]
      exact iA
    have iB' : Integrable ((Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
        (fun z => φ.toCylinder z / h * u z)) ((bulkMeasure d).restrict
          (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) := by
      rw [integrable_indicator_iff hmB, IntegrableOn,
        Measure.restrict_restrict hmB, inter_eq_left.mpr hBS]
      exact iB
    rw [integral_sub iA' iB', setIntegral_indicator hmA, setIntegral_indicator hmB,
      inter_eq_right.mpr hAS, inter_eq_right.mpr hBS]
  rw [hL, hR]

theorem measurable_pairKernel (T h : ℝ) (φ : C1PeriodicTest d) :
    Measurable (pairKernel T h φ) := by
  have hφc := continuous_toCylinder' φ
  unfold pairKernel
  refine Measurable.sub (Measurable.indicator ?_ (measurableSet_Ioo.prod MeasurableSet.univ))
    (Measurable.indicator ?_ (measurableSet_Ioo.prod MeasurableSet.univ))
  · exact (hφc.measurable.comp ((measurable_fst.sub_const h).prodMk measurable_snd)).div_const h
  · exact hφc.measurable.div_const h

theorem abs_pairKernel_le (φ : C1PeriodicTest d) (hφ : φ.InteriorTime T) {M : ℝ}
    (hM : ∀ w : ℝ × UnitAddTorus (Fin d), w.1 ∈ Icc 0 T → ‖φ.timeDeriv w‖ ≤ M)
    (hM0 : 0 ≤ M) {h : ℝ} (hh : 0 < h) (hhT : 2 * h < T) {z : ℝ × UnitAddTorus (Fin d)}
    (hz : z.1 ∈ Ioo 0 T) : |pairKernel T h φ z| ≤ 2 * M := by
  obtain ⟨t, x⟩ := z
  simp only at hz
  have f0 : φ.toCylinder (0, x) = 0 := hφ.1 (torusSection d x)
  have fT : φ.toCylinder (T, x) = 0 := hφ.2 (torusSection d x)
  have mem0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith⟩
  have memT : T ∈ Icc 0 T := ⟨by linarith, le_rfl⟩
  have memt : t ∈ Icc 0 T := ⟨hz.1.le, hz.2.le⟩
  unfold pairKernel
  by_cases hA : h < t <;> by_cases hB : t < T - h
  · have hAm : (t, x) ∈ Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := ⟨⟨hA, hz.2⟩, trivial⟩
    have hBm : (t, x) ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
      ⟨⟨hz.1, hB⟩, trivial⟩
    simp only [indicator_of_mem hAm, indicator_of_mem hBm]
    have hm : t - h ∈ Icc 0 T := ⟨by linarith, by linarith [hz.2]⟩
    have := abs_toCylinder_sub_le φ T hM x memt hm
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have e : |t - h - t| = h := by rw [show t - h - t = -h by ring, abs_neg, abs_of_pos hh]
    rw [e] at this
    nlinarith [this, hM0, hh]
  · have hAm : (t, x) ∈ Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := ⟨⟨hA, hz.2⟩, trivial⟩
    have hBm : (t, x) ∉ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
      fun hh' => hB hh'.1.2
    simp only [indicator_of_mem hAm, indicator_of_notMem hBm, sub_zero]
    have hm : t - h ∈ Icc 0 T := ⟨by linarith, by linarith [hz.2]⟩
    have := abs_toCylinder_sub_le φ T hM x memT hm
    rw [fT, sub_zero] at this
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have e : |t - h - T| ≤ 2 * h := by
      rw [abs_le]; constructor <;> linarith [hz.2]
    nlinarith [this, hM0, hh, mul_le_mul_of_nonneg_left e hM0]
  · have hAm : (t, x) ∉ Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := fun hh' => hA hh'.1.1
    have hBm : (t, x) ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
      ⟨⟨hz.1, hB⟩, trivial⟩
    simp only [indicator_of_notMem hAm, indicator_of_mem hBm, zero_sub, abs_neg]
    have := abs_toCylinder_sub_le φ T hM x mem0 memt
    rw [f0, sub_zero] at this
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have e : |t - 0| ≤ h := by rw [sub_zero, abs_of_pos hz.1]; linarith [not_lt.mp hA]
    nlinarith [this, hM0, hh, mul_le_mul_of_nonneg_left e hM0]
  · exfalso
    linarith [not_lt.mp hA, not_lt.mp hB]

theorem tendsto_pairKernel (φ : C1PeriodicTest d) {z : ℝ × UnitAddTorus (Fin d)}
    (hz : z.1 ∈ Ioo 0 T) :
    Tendsto (fun h => pairKernel T h φ z) (𝓝[>] 0) (𝓝 (-φ.timeDeriv z)) := by
  obtain ⟨t, x⟩ := z
  simp only at hz
  have hd : HasDerivAt (fun h : ℝ => φ.toCylinder (t - h, x)) (-φ.timeDeriv (t, x)) 0 := by
    have h0 : HasDerivAt (fun s => φ.toCylinder (s, x)) (φ.timeDeriv (t, x)) (t - 0) := by
      simpa using hasDerivAt_toCylinder_time φ t x
    have := h0.comp_const_sub t 0
    simpa using this
  have hs := hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) (fun h hh => ne_of_gt (mem_Ioi.mp hh)))
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min t (T - t) := by
    have : min t (T - t) > 0 := lt_min hz.1 (by linarith [hz.2])
    filter_upwards [Ioo_mem_nhdsGT this] with h hh using hh.2
  refine hs.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with h hh hpos
  have hpos : (0 : ℝ) < h := hpos
  have h1 : h < t := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : t < T - h := by linarith [lt_of_lt_of_le hh (min_le_right _ _)]
  have hAm : (t, x) ∈ Ioo h T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := ⟨⟨h1, hz.2⟩, trivial⟩
  have hBm : (t, x) ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    ⟨⟨hz.1, h2⟩, trivial⟩
  unfold pairKernel
  simp only [indicator_of_mem hAm, indicator_of_mem hBm, smul_eq_mul, zero_sub]
  ring_nf

/-- **Difference quotients converge to the weak time derivative.** For a periodic `C¹` test
vanishing on both time faces, `∫ φ D_h u → -∫ u ∂ₜφ` as `h → 0⁺`. -/
theorem tendsto_integral_timeQuot_mul (hT : 0 < T) {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : Integrable u (cylinderMeasure d T)) (φ : C1PeriodicTest d) (hφ : φ.InteriorTime T) :
    Tendsto (fun h => ∫ z, φ.toCylinder z * timeQuot T h u z ∂cylinderMeasure d T)
      (𝓝[>] 0) (𝓝 (-(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T))) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_timeDeriv φ T
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (T / 2) := Ioo_mem_nhdsGT (by linarith)
  have hcongr : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∫ z, φ.toCylinder z * timeQuot T h u z ∂cylinderMeasure d T =
        ∫ z, u z * pairKernel T h φ z ∂cylinderMeasure d T := by
    filter_upwards [hev] with h hh
    exact integral_mul_timeQuot hT hu φ hh.1 (by linarith [hh.2])
  refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
  have hlim : ∫ z, -(u z * φ.timeDeriv z) ∂cylinderMeasure d T =
      -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T) := integral_neg _
  rw [← hlim]
  have hae : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => 2 * M * ‖u z‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun h => hu.aestronglyMeasurable.mul
      (measurable_pairKernel T h φ).aestronglyMeasurable
  · filter_upwards [hev] with h hh
    filter_upwards [hae] with z hz
    calc ‖u z * pairKernel T h φ z‖ = ‖u z‖ * |pairKernel T h φ z| := by
          rw [norm_mul, Real.norm_eq_abs (pairKernel T h φ z)]
      _ ≤ ‖u z‖ * (2 * M) := mul_le_mul_of_nonneg_left
          (abs_pairKernel_le φ hφ hM hM0 hh.1 (by linarith [hh.2]) hz) (norm_nonneg _)
      _ = 2 * M * ‖u z‖ := by ring
  · exact hu.norm.const_mul _
  · filter_upwards [hae] with z hz
    have := (tendsto_pairKernel (T := T) φ hz).const_mul (u z)
    simpa using this

end Pairing

end

end AnalysisBase.BoundedVariation
