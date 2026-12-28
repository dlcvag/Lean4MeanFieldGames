/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVClassical
import AnalysisBase.BoundedVariation.BoxBVTestExt

/-!
# Uniqueness of the witnesses of `HasDomBV`

If `u` satisfies `HasDomBV` with two sets of witnesses, the witnesses agree: the spatial gradient
almost everywhere on the cylinder (direction by direction), the time measure as a measure, the
initial and terminal traces almost everywhere on `Ω`, and the lateral trace almost everywhere for
`dt ⊗ σ`. Together with `HasDomBV.of_contDiff` this says that the data of a `C¹` function are *the*
data of the class (`HasDomBV.classical_data`).

The proofs follow the box (`BoxBVUnique`): the gradient needs only the spatial identity with tests
vanishing on the lateral boundary; the time measure the time identity with tests vanishing at the
two time faces; the two time traces then follow from tests that are `t/T` and `1 - t/T` times a
function of `x`.

The lateral trace is new. The Green identity in direction `v` only sees `uLat` through
`uLat φ ⟪ν, v⟫`. Let `M = -χ ∇d` with `χ` the cutoff of `exists_collar_cutoff`: a globally `C¹`
vector field equal to the normal `ν` on `∂Ω`. For a `C¹` test `ψ` and an orthonormal basis `(eᵢ)`
the functions `φᵢ = ψ ⟪M, eᵢ⟫` are `C¹`, and on `∂Ω` (where `Σᵢ ⟪ν, eᵢ⟫² = ‖ν‖² = 1`)
`Σᵢ φᵢ ⟪ν, eᵢ⟫ = ψ`. So the difference of the two lateral traces integrates to zero against every
smooth `ψ`, hence vanishes `dt ⊗ σ`-almost everywhere (a density against a finite measure is
determined by smooth tests).

* `HasDomBV.gradient_unique`, `HasDomBV.timeMeasure_unique`, `HasDomBV.initialTrace_unique`,
  `HasDomBV.terminalTrace_unique`, `HasDomBV.lateralTrace_unique`, `HasDomBV.classical_data`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E}

/-- An integrable function times a continuous function is integrable on a bounded open set. -/
theorem domBV_integrable_restrict_mul_continuous (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f χ : E → ℝ} (hf : Integrable f (μ.restrict Ω)) (hχ : Continuous χ) :
    Integrable (fun x => f x * χ x) (μ.restrict Ω) := by
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hχ.continuousOn
  refine hf.mul_bdd hχ.aestronglyMeasurable (c := C) ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- A function with `tsupport` inside the open cylinder vanishes at the two time faces. -/
theorem domBV_test_time_zero {ψ : ℝ × E → ℝ} (hs : tsupport ψ ⊆ domCylinder Ω T) (x : E) :
    ψ (0, x) = 0 ∧ ψ (T, x) = 0 := by
  constructor
  · exact image_eq_zero_of_notMem_tsupport fun h => by simpa using (hs h).1
  · exact image_eq_zero_of_notMem_tsupport fun h => by simpa using (hs h).1

/-- A function with `tsupport` inside the open cylinder vanishes over the frontier of `Ω`. -/
theorem domBV_test_frontier_zero (hΩ : IsOpen Ω) {ψ : ℝ × E → ℝ}
    (hs : tsupport ψ ⊆ domCylinder Ω T) (z : ℝ × E) (hz : z.2 ∈ frontier Ω) : ψ z = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  rw [hΩ.frontier_eq] at hz
  exact hz.2 (hs h).2

end Helpers

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g g' : ℝ × E → E →L[ℝ] ℝ} {τ τ' : SignedMeasure (ℝ × E)} {u0 u0' uEnd uEnd' : E → ℝ}
  {uLat uLat' : ℝ × E → ℝ}

/-- **The spatial gradient is unique** (almost everywhere on the cylinder, in each direction),
whatever the other witnesses are. -/
theorem gradient_unique (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h' : HasDomBV Ω μ T u g' τ' u0' uEnd' uLat')
    (v : E) : (fun z => g z v) =ᵐ[domCylinderMeasure Ω μ T] fun z => g' z v := by
  have key := boxBV_ae_zero_of_smooth_tests (μ := (volume.prod μ : Measure (ℝ × E)))
    (domCylinder_isOpen (T := T) hC.isOpen_domain)
    (f := fun z => g z v - g' z v) ((h.integrable_g v).sub (h'.integrable_g v)) ?_
  · filter_upwards [key] with z hz
    simpa [sub_eq_zero] using hz
  · intro ψ hψ hc hs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hl : ∀ z : ℝ × E, z.2 ∈ frontier Ω → ψ z = 0 :=
      domBV_test_frontier_zero hC.isOpen_domain hs
    have e1 := h.space_weak hC hbdd hψ1 v hl
    have e2 := h'.space_weak hC hbdd hψ1 v hl
    have i1 := h.integrable_g_mul hC hbdd hψ.continuous v
    have i2 := h'.integrable_g_mul hC hbdd hψ.continuous v
    change ∫ z, ψ z * (g z v - g' z v) ∂domCylinderMeasure Ω μ T = 0
    have : ∫ z, ψ z * (g z v - g' z v) ∂domCylinderMeasure Ω μ T =
        (∫ z, g z v * ψ z ∂domCylinderMeasure Ω μ T) -
          ∫ z, g' z v * ψ z ∂domCylinderMeasure Ω μ T := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [this]
    linarith

/-- **The time derivative is unique**, as a signed measure. -/
theorem timeMeasure_unique (hC : C2Collar Ω δ U) (h : HasDomBV Ω μ T u g τ u0 uEnd uLat)
    (h' : HasDomBV Ω μ T u g' τ' u0' uEnd' uLat') : τ = τ' := by
  refine boxBV_signed_eq_of_smooth_tests (domCylinder_isOpen (T := T) hC.isOpen_domain)
    (h.variation_compl_eq_zero hC) (h'.variation_compl_eq_zero hC) fun ψ hψ hc hs => ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have e1 := h.time_weak hψ1 (fun x => (domBV_test_time_zero hs x).1)
    (fun x => (domBV_test_time_zero hs x).2)
  have e2 := h'.time_weak hψ1 (fun x => (domBV_test_time_zero hs x).1)
    (fun x => (domBV_test_time_zero hs x).2)
  linarith

/-- **The terminal trace is unique** (almost everywhere on `Ω`). -/
theorem terminalTrace_unique (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (hT : 0 < T)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h' : HasDomBV Ω μ T u g' τ' u0' uEnd' uLat') :
    uEnd =ᵐ[μ.restrict Ω] uEnd' := by
  have hτ := timeMeasure_unique hC h h'
  subst hτ
  have key := boxBV_ae_zero_of_smooth_tests (μ := μ) hC.isOpen_domain
    (f := fun x => uEnd x - uEnd' x) (h.integrable_uEnd.sub h'.integrable_uEnd) ?_
  · filter_upwards [key] with x hx
    simpa [sub_eq_zero] using hx
  · intro ψ hψ hc hs
    set φ : ℝ × E → ℝ := fun z => z.1 / T * ψ z.2 with hφ
    have hφ1 : ContDiff ℝ 1 φ :=
      ((contDiff_fst.div_const T).mul ((hψ.of_le (by simp)).comp contDiff_snd))
    have e1 := h.green_time φ hφ1
    have e2 := h'.green_time φ hφ1
    have h0 : ∀ x, φ (0, x) = 0 := fun x => by simp [hφ]
    have hT' : ∀ x, φ (T, x) = ψ x := fun x => by simp [hφ, div_self hT.ne']
    simp only [h0, hT', mul_zero, integral_zero, sub_zero] at e1 e2
    have i1 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd h.integrable_uEnd
      hψ.continuous
    have i2 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd h'.integrable_uEnd
      hψ.continuous
    have : ∫ x in Ω, ψ x * (uEnd x - uEnd' x) ∂μ =
        (∫ x, uEnd x * ψ x ∂μ.restrict Ω) - ∫ x, uEnd' x * ψ x ∂μ.restrict Ω := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [this]
    linarith

/-- **The initial trace is unique** (almost everywhere on `Ω`). -/
theorem initialTrace_unique (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (hT : 0 < T)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h' : HasDomBV Ω μ T u g' τ' u0' uEnd' uLat') :
    u0 =ᵐ[μ.restrict Ω] u0' := by
  have hτ := timeMeasure_unique hC h h'
  subst hτ
  have key := boxBV_ae_zero_of_smooth_tests (μ := μ) hC.isOpen_domain
    (f := fun x => u0 x - u0' x) (h.integrable_u0.sub h'.integrable_u0) ?_
  · filter_upwards [key] with x hx
    simpa [sub_eq_zero] using hx
  · intro ψ hψ hc hs
    set φ : ℝ × E → ℝ := fun z => (1 - z.1 / T) * ψ z.2 with hφ
    have hφ1 : ContDiff ℝ 1 φ :=
      ((contDiff_const.sub (contDiff_fst.div_const T)).mul
        ((hψ.of_le (by simp)).comp contDiff_snd))
    have e1 := h.green_time φ hφ1
    have e2 := h'.green_time φ hφ1
    have h0 : ∀ x, φ (0, x) = ψ x := fun x => by simp [hφ]
    have hT' : ∀ x, φ (T, x) = 0 := fun x => by simp [hφ, div_self hT.ne']
    simp only [h0, hT', mul_zero, integral_zero, add_zero] at e1 e2
    have i1 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd h.integrable_u0
      hψ.continuous
    have i2 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd h'.integrable_u0
      hψ.continuous
    have : ∫ x in Ω, ψ x * (u0 x - u0' x) ∂μ =
        (∫ x, u0 x * ψ x ∂μ.restrict Ω) - ∫ x, u0' x * ψ x ∂μ.restrict Ω := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [this]
    linarith

/-- **The lateral term vanishes on the difference of two lateral traces.** For every `C¹` test
`φ` and direction `v`, `∫ (uLat - uLat') φ ⟪ν, v⟫ d(dt ⊗ σ) = 0`, because the gradients agree
almost everywhere. -/
theorem lateral_diff_test (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h' : HasDomBV Ω μ T u g' τ' u0' uEnd' uLat')
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E) :
    ∫ z, (uLat z - uLat' z) * φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T =
      0 := by
  have hg := gradient_unique hC hbdd h h' v
  have e1 := h.green_space φ hφ v
  have e2 := h'.green_space φ hφ v
  have eg : ∫ z, (u z * fderiv ℝ φ z (0, v) + g z v * φ z) ∂domCylinderMeasure Ω μ T =
      ∫ z, (u z * fderiv ℝ φ z (0, v) + g' z v * φ z) ∂domCylinderMeasure Ω μ T := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with z hz
    rw [hz]
  have j1 := h.integrable_lateral hC hbdd hφ.continuous v
  have j2 := h'.integrable_lateral hC hbdd hφ.continuous v
  have : ∫ z, (uLat z - uLat' z) * φ z * inner ℝ (outerNormal Ω z.2) v
        ∂domLateralMeasure Ω μ T =
      (∫ z, uLat z * φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T) -
        ∫ z, uLat' z * φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T := by
    rw [← integral_sub j1 j2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  rw [this]
  linarith

/-- **The lateral trace is unique** (almost everywhere for `dt ⊗ σ` on the lateral boundary). -/
theorem lateralTrace_unique (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h' : HasDomBV Ω μ T u g' τ' u0' uEnd' uLat') :
    uLat =ᵐ[domLateralMeasure Ω μ T] uLat' := by
  have hfin := domBV_isFiniteMeasure_lateral (μ := μ) (T := T) hC hbdd
  have hD : Integrable (fun z => uLat z - uLat' z) (domLateralMeasure Ω μ T) :=
    h.integrable_uLat.sub h'.integrable_uLat
  have key := boxBV_ae_zero_of_smooth_tests_measure hD (V := univ) isOpen_univ (by simp) ?_
  · filter_upwards [key] with z hz
    simpa [sub_eq_zero] using hz
  · intro ψ hψ hc hs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_collar_cutoff hC
    have hM : ContDiff ℝ 1 (fun x => -(χ x • gradient (signedDist Ω) x)) :=
      (contDiff_smul_gradient hC hχ hχs).neg
    have hMν : ∀ x ∈ frontier Ω,
        -(χ x • gradient (signedDist Ω) x) = outerNormal Ω x := by
      intro x hx
      have hd : |signedDist Ω x| ≤ δ / 2 := by
        rw [(signedDist_eq_zero_iff hC.isOpen_domain hC.frontier_nonempty).2 hx, abs_zero]
        linarith [hC.delta_pos]
      rw [hχ1 x hd, one_smul]; rfl
    set b := stdOrthonormalBasis ℝ E with hb
    have hi : ∀ i, ∫ z, (uLat z - uLat' z) * (ψ z * inner ℝ (outerNormal Ω z.2) (b i) ^ 2)
        ∂domLateralMeasure Ω μ T = 0 := by
      intro i
      have hφi : ContDiff ℝ 1 fun z : ℝ × E =>
          ψ z * inner ℝ (-(χ z.2 • gradient (signedDist Ω) z.2)) (b i) :=
        hψ1.mul ((hM.comp contDiff_snd).inner ℝ contDiff_const)
      rw [← lateral_diff_test hC hbdd h h' hφi (b i)]
      refine integral_congr_ae ?_
      filter_upwards [domLateral_ae_mem (μ := μ) (T := T) hC hbdd] with z hz
      rw [hMν z.2 hz.2]
      ring
    have hint : ∀ i, Integrable (fun z => (uLat z - uLat' z) * (ψ z *
        inner ℝ (outerNormal Ω z.2) (b i) ^ 2)) (domLateralMeasure Ω μ T) := by
      intro i
      have h1 := domBV_integrable_lateral_mul (T := T) (μ := μ) hC hbdd hD hψ.continuous (b i)
      have h2 := domBV_integrable_lateral_mul (T := T) (μ := μ) hC hbdd h1
        (φ := fun _ => (1 : ℝ)) continuous_const (b i)
      refine h2.congr (Eventually.of_forall fun z => ?_)
      simp only; ring
    have hsum : ∫ z, ψ z * (uLat z - uLat' z) ∂domLateralMeasure Ω μ T =
        ∑ i, ∫ z, (uLat z - uLat' z) * (ψ z * inner ℝ (outerNormal Ω z.2) (b i) ^ 2)
          ∂domLateralMeasure Ω μ T := by
      rw [← integral_finsetSum _ fun i _ => hint i]
      refine integral_congr_ae ?_
      filter_upwards [domLateral_ae_mem (μ := μ) (T := T) hC hbdd] with z hz
      have hs := b.sum_sq_norm_inner_left (outerNormal Ω z.2)
      rw [norm_outerNormal_eq_one hC hz.2] at hs
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hs
      have : ∑ i, (uLat z - uLat' z) * (ψ z * inner ℝ (outerNormal Ω z.2) (b i) ^ 2) =
          (uLat z - uLat' z) * ψ z * ∑ i, inner ℝ (outerNormal Ω z.2) (b i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hs]; ring
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ => hi i

/-- **For a function of class `C¹` the witnesses are the classical data.** If `u` is of class `C¹`
and satisfies `HasDomBV` with some witnesses, then `g` is the spatial derivative of `u` a.e. on the
cylinder, `τ` is `∂ₜu · Leb|_Q`, `u0 = u(0, ·)` and `uEnd = u(T, ·)` a.e. on `Ω`, and `uLat = u`
a.e. for `dt ⊗ σ`. -/
theorem classical_data (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (hT : 0 < T)
    {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
    {uLat : ℝ × E → ℝ} {w : ℝ × E → ℝ} (h : HasDomBV Ω μ T w g τ u0 uEnd uLat)
    (hw : ContDiff ℝ 1 w) :
    (∀ v : E, (fun z => g z v) =ᵐ[domCylinderMeasure Ω μ T] fun z => fderiv ℝ w z (0, v)) ∧
      τ = (domCylinderMeasure Ω μ T).withDensityᵥ (fun z => fderiv ℝ w z (1, 0)) ∧
      u0 =ᵐ[μ.restrict Ω] (fun x => w (0, x)) ∧ uEnd =ᵐ[μ.restrict Ω] (fun x => w (T, x)) ∧
      uLat =ᵐ[domLateralMeasure Ω μ T] w := by
  have h' := HasDomBV.of_contDiff (μ := μ) hC hbdd hT.le hw
  exact ⟨fun v => gradient_unique hC hbdd h h' v, timeMeasure_unique hC h h',
    initialTrace_unique hC hbdd hT h h', terminalTrace_unique hC hbdd hT h h',
    lateralTrace_unique hC hbdd h h'⟩

end HasDomBV

end

end AnalysisBase.BoundedVariation
