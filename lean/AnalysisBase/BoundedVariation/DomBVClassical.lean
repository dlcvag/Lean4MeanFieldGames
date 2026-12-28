/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBV

/-!
# A `C¹` function satisfies `HasDomBV`

The two Green identities on the cylinder `(0, T) × Ω` over a bounded `C²` domain, for functions of
class `C¹` on `ℝ × E` (nothing vanishes), and the non-vacuity of `HasDomBV`.

* `domCylinder_time_green`: `∫∫_Q ∂ₜφ = ∫_Ω φ(T, ·) - ∫_Ω φ(0, ·)`, by Fubini and the fundamental
  theorem of calculus in time.
* `domCylinder_space_green`: `∫∫_Q ∂ᵥφ = ∫ φ ⟪ν, v⟫ d(dt ⊗ σ)`, by Fubini and `gaussGreen` on the
  time slices.
* `HasDomBV.of_contDiff`: a function `w` of class `C¹` on `ℝ × E` is in the class, with the
  classical gradient, the time measure `∂ₜw · Leb|_Q`, and the values of `w` as traces. So the
  definition is neither empty nor contradictory.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E}

private theorem domBV_continuous_fderiv_apply {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (v : ℝ × E) : Continuous fun z => fderiv ℝ φ z v :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem domBV_fderiv_mul_apply {f h : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f)
    (hh : ContDiff ℝ 1 h) (z v : ℝ × E) :
    fderiv ℝ (fun y => f y * h y) z v = f z * fderiv ℝ h z v + h z * fderiv ℝ f z v := by
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero z) (hh.differentiable one_ne_zero z)]
  simp

private theorem domBV_hasDerivAt_time {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) (t : ℝ) :
    HasDerivAt (fun r => φ (r, x)) (fderiv ℝ φ (t, x) (1, 0)) t :=
  (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem domBV_fderiv_space_slice {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) (x v : E) :
    fderiv ℝ (fun y => φ (t, y)) x v = fderiv ℝ φ (t, x) (0, v) := by
  have h := (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  rw [show (fun y => φ (t, y)) = φ ∘ (fun y => (t, y)) from rfl, h.fderiv]
  simp

/-- **Time Green identity on the cylinder.** For `φ` of class `C¹` on `ℝ × E` and `0 ≤ T`,
`∫∫_Q ∂ₜφ = ∫_Ω φ(T, ·) - ∫_Ω φ(0, ·)`; `φ` need not vanish anywhere. -/
theorem domCylinder_time_green (hbdd : Bornology.IsBounded Ω) (hT : 0 ≤ T) {φ : ℝ × E → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∫ z, fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T =
      (∫ x, φ (T, x) ∂μ.restrict Ω) - ∫ x, φ (0, x) ∂μ.restrict Ω := by
  have hint := domBV_integrable_cylinder_of_continuous (μ := μ) (T := T) hbdd
    (domBV_continuous_fderiv_apply hφ (1, 0))
  rw [domCylinderMeasure_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  have hinner : ∀ x : E,
      ∫ t, fderiv ℝ φ (t, x) (1, 0) ∂volume.restrict (Ioo 0 T) = φ (T, x) - φ (0, x) := by
    intro x
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => domBV_hasDerivAt_time hφ x t) ?_
    exact ((domBV_continuous_fderiv_apply hφ (1, 0)).comp
      (Continuous.prodMk_left x)).intervalIntegrable 0 T
  simp_rw [hinner]
  rw [integral_sub]
  · exact domBV_integrable_restrict_of_continuous hbdd
      (hφ.continuous.comp (Continuous.prodMk_right T))
  · exact domBV_integrable_restrict_of_continuous hbdd
      (hφ.continuous.comp (Continuous.prodMk_right 0))

/-- A continuous function is integrable for the lateral measure. -/
theorem domBV_integrable_lateral_of_continuous (hC : C2Collar Ω δ U)
    (hbdd : Bornology.IsBounded Ω) {f : ℝ × E → ℝ} (hf : Continuous f) :
    Integrable f (domLateralMeasure Ω μ T) := by
  have := domBV_isFiniteMeasure_lateral (μ := μ) (T := T) hC hbdd
  obtain ⟨C, hC'⟩ := (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact
    (Icc (0 : ℝ) T ×ˢ closure Ω)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [domLateral_ae_mem (μ := μ) (T := T) hC hbdd] with z hz
  exact hC' z ⟨hz.1, frontier_subset_closure hz.2⟩

/-- **Space Green identity on the cylinder.** For `φ` of class `C¹` and a direction `v`,
`∫∫_Q ∂ᵥφ = ∫ φ ⟪ν, v⟫ d(dt ⊗ σ)`, with `ν` the outer unit normal and `σ` the collar surface
measure. -/
theorem domCylinder_space_green (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E) :
    ∫ z, fderiv ℝ φ z (0, v) ∂domCylinderMeasure Ω μ T =
      ∫ z, φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T := by
  have hint := domBV_integrable_cylinder_of_continuous (μ := μ) (T := T) hbdd
    (domBV_continuous_fderiv_apply hφ (0, v))
  have hlat : Integrable (fun z => φ z * inner ℝ (outerNormal Ω z.2) v)
      (domLateralMeasure Ω μ T) := by
    have := domBV_isFiniteMeasure_lateral (μ := μ) (T := T) hC hbdd
    have h1 := domBV_integrable_lateral_mul (T := T) (μ := μ) hC hbdd
      (f := fun _ => (1 : ℝ)) (integrable_const 1) hφ.continuous v
    simpa using h1
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) hC hbdd
  have := domBV_isFiniteMeasure_restrict (μ := μ) hbdd
  rw [domCylinderMeasure_eq_prod] at hint ⊢
  unfold domLateralMeasure at hlat ⊢
  rw [integral_prod _ hint, integral_prod _ hlat]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hslice : ContDiff ℝ 1 fun y : E => φ (t, y) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have h := gaussGreen (μ := μ) hC hbdd hslice v
  simp_rw [domBV_fderiv_space_slice hφ] at h
  exact h

namespace HasDomBV

/-- **A `C¹` function is of anisotropic bounded variation on the cylinder over a domain**, with
the classical gradient, the time measure `∂ₜw` on the cylinder, and the values of `w` as traces.
(The definition is neither empty nor contradictory.) -/
theorem of_contDiff (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    {w : ℝ × E → ℝ} (hw : ContDiff ℝ 1 w) :
    HasDomBV Ω μ T w (fun z => (fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((domCylinderMeasure Ω μ T).withDensityᵥ fun z => fderiv ℝ w z (1, 0))
      (fun x => w (0, x)) (fun x => w (T, x)) w := by
  have hfin := domBV_isFiniteMeasure_cylinder (μ := μ) (T := T) hbdd
  have hcont : ∀ {f : ℝ × E → ℝ}, Continuous f → Integrable f (domCylinderMeasure Ω μ T) :=
    fun hf => domBV_integrable_cylinder_of_continuous hbdd hf
  have hut : Integrable (fun z => fderiv ℝ w z (1, 0)) (domCylinderMeasure Ω μ T) :=
    hcont (domBV_continuous_fderiv_apply hw _)
  refine ⟨hcont hw.continuous, fun v => hcont (domBV_continuous_fderiv_apply hw _), ?_,
    domBV_integrable_restrict_of_continuous hbdd
      (hw.continuous.comp (Continuous.prodMk_right 0)),
    domBV_integrable_restrict_of_continuous hbdd
      (hw.continuous.comp (Continuous.prodMk_right T)),
    domBV_integrable_lateral_of_continuous hC hbdd hw.continuous, ?_, ?_⟩
  · intro A hA hAd
    rw [withDensityᵥ_apply hut hA, Measure.restrict_restrict hA,
      Set.disjoint_iff_inter_eq_empty.mp hAd]
    simp
  · intro φ hφ
    have h := domCylinder_time_green (μ := μ) hbdd hT (hw.mul hφ)
    obtain ⟨C, hCb⟩ := (isCompact_Icc.prod hbdd.isCompact_closure : IsCompact
      (Icc (0 : ℝ) T ×ˢ closure Ω)).exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hvm : ∫ᵛ z, φ z ∂•((domCylinderMeasure Ω μ T).withDensityᵥ
        fun z => fderiv ℝ w z (1, 0)) =
        ∫ z, φ z * fderiv ℝ w z (1, 0) ∂domCylinderMeasure Ω μ T := by
      refine boxBV_integral_withDensityᵥ_bounded hut hφ.continuous.aestronglyMeasurable
        (C := C) ?_
      filter_upwards [ae_restrict_mem (measurableSet_domCylinder hC.isOpen_domain)] with z hz
      exact hCb z (domCylinder_subset_Icc Ω T hz)
    have h1 : Integrable (fun z => w z * fderiv ℝ φ z (1, 0)) (domCylinderMeasure Ω μ T) :=
      hcont (hw.continuous.mul (domBV_continuous_fderiv_apply hφ _))
    have h2 : Integrable (fun z => φ z * fderiv ℝ w z (1, 0)) (domCylinderMeasure Ω μ T) :=
      hcont (hφ.continuous.mul (domBV_continuous_fderiv_apply hw _))
    simp only [domBV_fderiv_mul_apply hw hφ, integral_add h1 h2] at h
    rw [hvm]
    linarith
  · intro φ hφ v
    have hphi := domCylinder_space_green (μ := μ) (T := T) hC hbdd (hw.mul hφ) v
    have h1 : Integrable (fun z => w z * fderiv ℝ φ z (0, v)) (domCylinderMeasure Ω μ T) :=
      hcont (hw.continuous.mul (domBV_continuous_fderiv_apply hφ _))
    have h2 : Integrable (fun z => fderiv ℝ w z (0, v) * φ z) (domCylinderMeasure Ω μ T) :=
      hcont ((domBV_continuous_fderiv_apply hw _).mul hφ.continuous)
    have hp : ∀ z, fderiv ℝ (fun y => w y * φ y) z (0, v) =
        w z * fderiv ℝ φ z (0, v) + fderiv ℝ w z (0, v) * φ z := by
      intro z
      rw [domBV_fderiv_mul_apply hw hφ]; ring
    simp only [hp] at hphi
    simpa [integral_add h1 h2] using hphi

end HasDomBV

end

end AnalysisBase.BoundedVariation
