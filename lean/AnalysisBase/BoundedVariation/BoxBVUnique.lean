/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVDefs
import AnalysisBase.BoundedVariation.BoxBVTestExt

/-!
# Uniqueness of the witnesses of `HasBoxBV`

If `u` satisfies `HasBoxBV` with two sets of witnesses, the witnesses agree: the spatial gradient
almost everywhere, the time measure as a measure, the initial and terminal traces almost everywhere
on the box and the lateral trace almost everywhere for `dt ⊗ σ`. Together with
`HasBoxBV.of_contDiff` this says that the data of a `C¹` function are *the* data of the class.

The order of the proofs is the order of the dependences: the gradient needs only the spatial
Green identity with tests vanishing on the lateral boundary; the time measure only the time identity
with tests vanishing at both time faces (a Riesz uniqueness statement for finite signed measures,
`boxBV_signed_eq_of_smooth_tests`); the two time traces then follow from tests that are
`t/T` and `1 - t/T` times a function of `x`; the lateral trace follows from the spatial identity
with tests supported near one face, as an identity between finite signed measures on the face.

* `HasBoxBV.gradient_unique`, `HasBoxBV.timeMeasure_unique`, `HasBoxBV.initialTrace_unique`,
  `HasBoxBV.terminalTrace_unique`, `HasBoxBV.lateralTrace_unique`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- Lebesgue measure on `ℝ × (Fin N → ℝ)` is an additive Haar measure (as a product). -/
local instance boxBV_isAddHaarMeasure_volume_prod (N : ℕ) :
    (volume : Measure (ℝ × (Fin N → ℝ))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The open cylinder is open. -/
theorem boxBV_isOpen_cylinder (a b : Fin N → ℝ) (T : ℝ) : IsOpen (boxCylinder a b T) :=
  isOpen_Ioo.prod (isOpen_boxOpen a b)

/-- An integrable function times a continuous function is integrable on the box. -/
theorem boxBV_integrable_box_mul_continuous (a b : Fin N → ℝ) {f χ : (Fin N → ℝ) → ℝ}
    (hf : Integrable f (boxMeasure a b)) (hχ : Continuous χ) :
    Integrable (fun x => f x * χ x) (boxMeasure a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hχ.continuousOn
  refine hf.mul_bdd hχ.aestronglyMeasurable (c := C) ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx
  exact hC x (boxOpen_subset_Icc a b hx)

end

section TestVanish

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- A function with `tsupport` inside the open cylinder vanishes at the two time faces. -/
theorem boxBV_test_time_zero {ψ : ℝ × (Fin N → ℝ) → ℝ}
    (hs : tsupport ψ ⊆ boxCylinder a b T) (x : Fin N → ℝ) :
    ψ (0, x) = 0 ∧ ψ (T, x) = 0 := by
  constructor
  · exact image_eq_zero_of_notMem_tsupport fun h => by simpa using (hs h).1
  · exact image_eq_zero_of_notMem_tsupport fun h => by simpa using (hs h).1

/-- A function with `tsupport` inside the open cylinder vanishes on the lateral boundary. -/
theorem boxBV_test_lateral_zero {ψ : ℝ × (Fin N → ℝ) → ℝ}
    (hs : tsupport ψ ⊆ boxCylinder a b T) (i : Fin N) (z : ℝ × (Fin N → ℝ))
    (hz : z.2 i = a i ∨ z.2 i = b i) : ψ z = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have := ((mem_boxOpen a b).mp (hs h).2) i
  rcases hz with hz | hz <;> simp [hz] at this

end TestVanish

namespace HasBoxBV

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g g' : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ τ' : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 u0' uEnd uEnd' : (Fin N → ℝ) → ℝ} {uLat uLat' : ℝ × (Fin N → ℝ) → ℝ}

/-- **The spatial gradient is unique** (almost everywhere on the cylinder), whatever the other
witnesses are. -/
theorem gradient_unique (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h' : HasBoxBV a b T u g' τ' u0' uEnd' uLat') (i : Fin N) :
    (fun z => g z i) =ᵐ[boxCylinderMeasure a b T] fun z => g' z i := by
  have hU := boxBV_isOpen_cylinder a b T
  have key := boxBV_ae_zero_of_smooth_tests (μ := (volume : Measure (ℝ × (Fin N → ℝ)))) hU
    (f := fun z => g z i - g' z i) ((h.integrable_g i).sub (h'.integrable_g i)) ?_
  · filter_upwards [key] with z hz
    simpa [sub_eq_zero] using hz
  · intro ψ hψ hc hs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hl : ∀ z : ℝ × (Fin N → ℝ), (z.2 i = a i ∨ z.2 i = b i) → ψ z = 0 :=
      boxBV_test_lateral_zero hs i
    have e1 := h.space_weak hψ1 i hl
    have e2 := h'.space_weak hψ1 i hl
    have i1 := boxBV_integrable_mul_continuous a b T (h.integrable_g i) hψ.continuous
    have i2 := boxBV_integrable_mul_continuous a b T (h'.integrable_g i) hψ.continuous
    have : ∫ x in boxCylinder a b T, ψ x * (g x i - g' x i) ∂volume =
        (∫ z, g z i * ψ z ∂boxCylinderMeasure a b T) -
          ∫ z, g' z i * ψ z ∂boxCylinderMeasure a b T := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [this]
    linarith

/-- **The time derivative is unique**, as a signed measure. -/
theorem timeMeasure_unique (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h' : HasBoxBV a b T u g' τ' u0' uEnd' uLat') : τ = τ' := by
  have hU := boxBV_isOpen_cylinder a b T
  refine boxBV_signed_eq_of_smooth_tests hU h.variation_compl_eq_zero
    h'.variation_compl_eq_zero fun ψ hψ hc hs => ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have e1 := h.time_weak hψ1 (fun x => (boxBV_test_time_zero hs x).1)
    (fun x => (boxBV_test_time_zero hs x).2)
  have e2 := h'.time_weak hψ1 (fun x => (boxBV_test_time_zero hs x).1)
    (fun x => (boxBV_test_time_zero hs x).2)
  linarith

/-- **The terminal trace is unique** (almost everywhere on the box). -/
theorem terminalTrace_unique (hT : 0 < T) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h' : HasBoxBV a b T u g' τ' u0' uEnd' uLat') : uEnd =ᵐ[boxMeasure a b] uEnd' := by
  have hτ := timeMeasure_unique h h'
  subst hτ
  have key := boxBV_ae_zero_of_smooth_tests (μ := (volume : Measure (Fin N → ℝ)))
    (isOpen_boxOpen a b) (f := fun x => uEnd x - uEnd' x)
    (h.integrable_uEnd.sub h'.integrable_uEnd) ?_
  · filter_upwards [key] with x hx
    simpa [sub_eq_zero] using hx
  · intro ψ hψ hc hs
    set φ : ℝ × (Fin N → ℝ) → ℝ := fun z => z.1 / T * ψ z.2 with hφ
    have hφ1 : ContDiff ℝ 1 φ :=
      ((contDiff_fst.div_const T).mul ((hψ.of_le (by simp)).comp contDiff_snd))
    have e1 := h.green_time φ hφ1
    have e2 := h'.green_time φ hφ1
    have h0 : ∀ x, φ (0, x) = 0 := fun x => by simp [hφ]
    have hT' : ∀ x, φ (T, x) = ψ x := fun x => by simp [hφ, div_self hT.ne']
    simp only [h0, hT', mul_zero, integral_zero, sub_zero] at e1 e2
    have i1 := boxBV_integrable_box_mul_continuous a b h.integrable_uEnd hψ.continuous
    have i2 := boxBV_integrable_box_mul_continuous a b h'.integrable_uEnd hψ.continuous
    have : ∫ x in boxOpen a b, ψ x * (uEnd x - uEnd' x) ∂volume =
        (∫ x, uEnd x * ψ x ∂boxMeasure a b) - ∫ x, uEnd' x * ψ x ∂boxMeasure a b := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [this]
    linarith

/-- **The initial trace is unique** (almost everywhere on the box). -/
theorem initialTrace_unique (hT : 0 < T) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h' : HasBoxBV a b T u g' τ' u0' uEnd' uLat') : u0 =ᵐ[boxMeasure a b] u0' := by
  have hτ := timeMeasure_unique h h'
  subst hτ
  have key := boxBV_ae_zero_of_smooth_tests (μ := (volume : Measure (Fin N → ℝ)))
    (isOpen_boxOpen a b) (f := fun x => u0 x - u0' x)
    (h.integrable_u0.sub h'.integrable_u0) ?_
  · filter_upwards [key] with x hx
    simpa [sub_eq_zero] using hx
  · intro ψ hψ hc hs
    set φ : ℝ × (Fin N → ℝ) → ℝ := fun z => (1 - z.1 / T) * ψ z.2 with hφ
    have hφ1 : ContDiff ℝ 1 φ :=
      ((contDiff_const.sub (contDiff_fst.div_const T)).mul
        ((hψ.of_le (by simp)).comp contDiff_snd))
    have e1 := h.green_time φ hφ1
    have e2 := h'.green_time φ hφ1
    have h0 : ∀ x, φ (0, x) = ψ x := fun x => by simp [hφ]
    have hT' : ∀ x, φ (T, x) = 0 := fun x => by simp [hφ, div_self hT.ne']
    simp only [h0, hT', mul_zero, integral_zero, add_zero] at e1 e2
    have i1 := boxBV_integrable_box_mul_continuous a b h.integrable_u0 hψ.continuous
    have i2 := boxBV_integrable_box_mul_continuous a b h'.integrable_u0 hψ.continuous
    have : ∫ x in boxOpen a b, ψ x * (u0 x - u0' x) ∂volume =
        (∫ x, u0 x * ψ x ∂boxMeasure a b) - ∫ x, u0' x * ψ x ∂boxMeasure a b := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [this]
    linarith

/-- The lateral trace is integrable for each face measure. -/
theorem integrable_uLat_face (h : HasBoxBV a b T u g τ u0 uEnd uLat) (i : Fin N) (upper : Bool) :
    Integrable uLat (boxLateralFaceMeasure a b T i upper) := by
  have h1 := h.integrable_uLat
  rw [boxLateralMeasure_eq_sum] at h1
  have h2 := (integrable_finsetSum_measure.1 h1) i (Finset.mem_univ i)
  rcases integrable_add_measure.1 h2 with ⟨h3, h4⟩
  cases upper
  · exact h3
  · exact h4

/-- The core of the uniqueness of the lateral trace on one face: `W` is an open set of values of
`xᵢ` containing the coordinate of the face and not that of the opposite face. -/
theorem lateralFace_ae_eq_aux (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h' : HasBoxBV a b T u g' τ' u0' uEnd' uLat') (i : Fin N) (upper : Bool) {W : Set ℝ}
    (hWo : IsOpen W) (hface : (if upper then b i else a i) ∈ W)
    (hopp : (if upper then a i else b i) ∉ W) :
    uLat =ᵐ[boxLateralFaceMeasure a b T i upper] uLat' := by
  have hg := gradient_unique h h' i
  have hD : Integrable (fun z => uLat z - uLat' z) (boxLateralFaceMeasure a b T i upper) :=
    (integrable_uLat_face h i upper).sub (integrable_uLat_face h' i upper)
  have hVo : IsOpen {z : ℝ × (Fin N → ℝ) | z.2 i ∈ W} :=
    hWo.preimage ((continuous_apply i).comp continuous_snd)
  have hνV : boxLateralFaceMeasure a b T i upper {z : ℝ × (Fin N → ℝ) | z.2 i ∈ W}ᶜ = 0 := by
    have := boxBV_lateralFace_ae_coord a b T i upper
    rw [ae_iff] at this
    refine measure_mono_null (fun z hz => ?_) this
    intro hzc
    exact hz (show z.2 i ∈ W by rw [hzc]; exact hface)
  have key := boxBV_ae_zero_of_smooth_tests_measure hD hVo hνV ?_
  · filter_upwards [key] with z hz
    simpa [sub_eq_zero] using hz
  · intro ψ hψ hc hs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
    have hvan : ∀ z : ℝ × (Fin N → ℝ), z.2 i = (if upper then a i else b i) → ψ z = 0 :=
      fun z hz => image_eq_zero_of_notMem_tsupport fun hh => hopp (by rw [← hz]; exact hs hh)
    have iψ : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Integrable f (boxLateralFaceMeasure a b T i upper) →
        Integrable (fun z => f z * ψ z) (boxLateralFaceMeasure a b T i upper) :=
      fun f hf => hf.mul_bdd hψ.continuous.aestronglyMeasurable (c := C)
        (Eventually.of_forall hC)
    have e1 := h.green_space ψ hψ1 i
    have e2 := h'.green_space ψ hψ1 i
    have eg : ∫ z, (u z * fderiv ℝ ψ z (0, Pi.single i 1) + g z i * ψ z)
          ∂boxCylinderMeasure a b T =
        ∫ z, (u z * fderiv ℝ ψ z (0, Pi.single i 1) + g' z i * ψ z)
          ∂boxCylinderMeasure a b T := by
      refine integral_congr_ae ?_
      filter_upwards [hg] with z hz
      rw [hz]
    have hmain : ∫ z, uLat z * ψ z ∂boxLateralFaceMeasure a b T i upper =
        ∫ z, uLat' z * ψ z ∂boxLateralFaceMeasure a b T i upper := by
      cases upper
      · have z1 := boxBV_integral_lateralFace_eq_zero a b T i true uLat ψ
          (fun z hz => hvan z (by simpa using hz))
        have z2 := boxBV_integral_lateralFace_eq_zero a b T i true uLat' ψ
          (fun z hz => hvan z (by simpa using hz))
        rw [z1] at e1
        rw [z2] at e2
        linarith
      · have z1 := boxBV_integral_lateralFace_eq_zero a b T i false uLat ψ
          (fun z hz => hvan z (by simpa using hz))
        have z2 := boxBV_integral_lateralFace_eq_zero a b T i false uLat' ψ
          (fun z hz => hvan z (by simpa using hz))
        rw [z1] at e1
        rw [z2] at e2
        linarith
    have : ∫ z, ψ z * (uLat z - uLat' z) ∂boxLateralFaceMeasure a b T i upper =
        (∫ z, uLat z * ψ z ∂boxLateralFaceMeasure a b T i upper) -
          ∫ z, uLat' z * ψ z ∂boxLateralFaceMeasure a b T i upper := by
      rw [← integral_sub (iψ _ (integrable_uLat_face h i upper))
        (iψ _ (integrable_uLat_face h' i upper))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [this, hmain, sub_self]

/-- **The lateral trace is unique on each face** (almost everywhere for `dt ⊗ σ` on the face).
The proof is an identity between signed measures on the face, tested against smooth functions
supported in the half-space `{xᵢ > (aᵢ + bᵢ)/2}` (resp. `<`), which vanish on the opposite face. -/
theorem lateralFace_ae_eq (hab : ∀ i, a i < b i) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h' : HasBoxBV a b T u g' τ' u0' uEnd' uLat') (i : Fin N) (upper : Bool) :
    uLat =ᵐ[boxLateralFaceMeasure a b T i upper] uLat' := by
  have hamid : a i < (a i + b i) / 2 := by have := hab i; linarith
  have hbmid : (a i + b i) / 2 < b i := by have := hab i; linarith
  cases upper
  · exact lateralFace_ae_eq_aux h h' i false (W := Iio ((a i + b i) / 2)) isOpen_Iio
      (by simpa using hamid) (by simpa using hbmid.le)
  · exact lateralFace_ae_eq_aux h h' i true (W := Ioi ((a i + b i) / 2)) isOpen_Ioi
      (by simpa using hbmid) (by simpa using hamid.le)

/-- **The lateral trace is unique** (almost everywhere for `dt ⊗ σ` on the lateral boundary). -/
theorem lateralTrace_unique (hab : ∀ i, a i < b i) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h' : HasBoxBV a b T u g' τ' u0' uEnd' uLat') :
    uLat =ᵐ[boxLateralMeasure a b T] uLat' := by
  rw [boxLateralMeasure_eq_sum]
  change ∀ᵐ x ∂(∑ i, (boxLateralFaceMeasure a b T i false + boxLateralFaceMeasure a b T i true)),
    uLat x = uLat' x
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  exact ⟨lateralFace_ae_eq hab h h' i false, lateralFace_ae_eq hab h h' i true⟩

/-- **For a function of class `C¹` the witnesses are the classical data.** If `u` is of class `C¹`
and satisfies `HasBoxBV` with some witnesses, then `g` is the gradient `∇ₓ u` almost everywhere, `τ`
is `∂ₜu dx dt` on the cylinder, `u0 = u(0,·)` and `uEnd = u(T,·)` almost everywhere on the box, and
`uLat = u` almost everywhere for `dt ⊗ σ`. -/
theorem classical_data {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ} (hab : ∀ i, a i < b i)
    (hT : 0 < T) {u : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {g : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {τ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))} {u0 uEnd : (Fin (n + 1) → ℝ) → ℝ}
    {uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ} (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (hu : ContDiff ℝ 1 u) :
    (∀ i, (fun z => g z i) =ᵐ[boxCylinderMeasure a b T]
        fun z => fderiv ℝ u z (0, Pi.single i 1)) ∧
      τ = (boxCylinderMeasure a b T).withDensityᵥ (fun z => fderiv ℝ u z (1, 0)) ∧
      u0 =ᵐ[boxMeasure a b] (fun x => u (0, x)) ∧ uEnd =ᵐ[boxMeasure a b] (fun x => u (T, x)) ∧
      uLat =ᵐ[boxLateralMeasure a b T] u := by
  have h' := HasBoxBV.of_contDiff hab hT.le hu
  exact ⟨fun i => gradient_unique h h' i, timeMeasure_unique h h',
    initialTrace_unique hT h h', terminalTrace_unique hT h h', lateralTrace_unique hab h h'⟩


end HasBoxBV

end

end AnalysisBase.BoundedVariation
