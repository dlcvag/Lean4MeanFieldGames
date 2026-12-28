/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVUnique

/-!
# The linear structure of anisotropic bounded variation on the cylinder over a domain

`HasDomBV` is stable under linear combinations, with the gradient, the time measure and the three
traces combining linearly. Adding a function of class `C¹` is a special case.

* `HasDomBV.lincomb`, `HasDomBV.add`, `HasDomBV.smul`, `HasDomBV.neg`, `HasDomBV.sub`.
* `HasDomBV.add_contDiff`: `u + w` for `w` of class `C¹`, with the classical data of `w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u v : ℝ × E → ℝ}
  {g k : ℝ × E → E →L[ℝ] ℝ} {τ σ : SignedMeasure (ℝ × E)} {u0 v0 uEnd vEnd : E → ℝ}
  {uLat vLat : ℝ × E → ℝ}

private theorem integral_lincomb {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f₁ f₂ : X → ℝ} (c e : ℝ) (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν) :
    ∫ x, (c * f₁ x + e * f₂ x) ∂ν = c * ∫ x, f₁ x ∂ν + e * ∫ x, f₂ x ∂ν := by
  rw [integral_add (h₁.const_mul c) (h₂.const_mul e), integral_const_mul, integral_const_mul]

/-- **Anisotropic bounded variation on the cylinder over a domain is a linear condition.** The
gradient, time measure and traces of `c u + e v` are the same combinations of those of `u` and
`v`. -/
theorem lincomb (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (c e : ℝ)
    (h₁ : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h₂ : HasDomBV Ω μ T v k σ v0 vEnd vLat) :
    HasDomBV Ω μ T (fun z => c * u z + e * v z) (fun z => c • g z + e • k z)
      (c • τ + e • σ) (fun x => c * u0 x + e * v0 x) (fun x => c * uEnd x + e * vEnd x)
      (fun z => c * uLat z + e * vLat z) := by
  refine ⟨(h₁.integrable_u.const_mul c).add (h₂.integrable_u.const_mul e),
    fun w => ?_, ?_,
    (h₁.integrable_u0.const_mul c).add (h₂.integrable_u0.const_mul e),
    (h₁.integrable_uEnd.const_mul c).add (h₂.integrable_uEnd.const_mul e),
    (h₁.integrable_uLat.const_mul c).add (h₂.integrable_uLat.const_mul e), ?_, ?_⟩
  · refine (((h₁.integrable_g w).const_mul c).add ((h₂.integrable_g w).const_mul e)).congr
      (Eventually.of_forall fun z => ?_)
    simp
  · intro A hA hd
    simp [h₁.carried A hA hd, h₂.carried A hA hd]
  · intro φ hφ
    have hc : Continuous φ := hφ.continuous
    have i1 := h₁.integrable_test hC hbdd hc
    have i2 := h₂.integrable_test hC hbdd hc
    have e1 := h₁.green_time φ hφ
    have e2 := h₂.green_time φ hφ
    have a1 := h₁.integrable_u_mul_fderiv hC hbdd hφ (1, 0)
    have a2 := h₂.integrable_u_mul_fderiv hC hbdd hφ (1, 0)
    have hT : Continuous fun x : E => φ (T, x) := hc.comp (Continuous.prodMk_right T)
    have h0 : Continuous fun x : E => φ (0, x) := hc.comp (Continuous.prodMk_right 0)
    have b1 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd
      h₁.integrable_uEnd hT
    have b2 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd
      h₂.integrable_uEnd hT
    have b3 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd
      h₁.integrable_u0 h0
    have b4 := domBV_integrable_restrict_mul_continuous hC.isOpen_domain hbdd
      h₂.integrable_u0 h0
    have l1 : (fun z => (c * u z + e * v z) * fderiv ℝ φ z (1, 0)) =
        fun z => c * (u z * fderiv ℝ φ z (1, 0)) + e * (v z * fderiv ℝ φ z (1, 0)) := by
      funext z; ring
    have l2 : (fun x => (c * uEnd x + e * vEnd x) * φ (T, x)) =
        fun x => c * (uEnd x * φ (T, x)) + e * (vEnd x * φ (T, x)) := by
      funext x; ring
    have l3 : (fun x => (c * u0 x + e * v0 x) * φ (0, x)) =
        fun x => c * (u0 x * φ (0, x)) + e * (v0 x * φ (0, x)) := by
      funext x; ring
    rw [l1, integral_lincomb c e a1 a2, VectorMeasure.integral_add_vectorMeasure
      (i1.smul_vectorMeasure c) (i2.smul_vectorMeasure e),
      VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_smul_vectorMeasure,
      l2, l3, integral_lincomb c e b1 b2, integral_lincomb c e b3 b4, e1, e2]
    simp only [smul_eq_mul]
    ring
  · intro φ hφ w
    have hc : Continuous φ := hφ.continuous
    have e1 := h₁.green_space φ hφ w
    have e2 := h₂.green_space φ hφ w
    have a1 := h₁.integrable_u_mul_fderiv hC hbdd hφ (0, w)
    have a2 := h₂.integrable_u_mul_fderiv hC hbdd hφ (0, w)
    have g1 := h₁.integrable_g_mul hC hbdd hc w
    have g2 := h₂.integrable_g_mul hC hbdd hc w
    have f1 := h₁.integrable_lateral hC hbdd hc w
    have f2 := h₂.integrable_lateral hC hbdd hc w
    have l1 : (fun z => (c * u z + e * v z) * fderiv ℝ φ z (0, w) +
        (c • g z + e • k z) w * φ z) =
        fun z => c * (u z * fderiv ℝ φ z (0, w) + g z w * φ z) +
          e * (v z * fderiv ℝ φ z (0, w) + k z w * φ z) := by
      funext z; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]; ring
    have l2 : (fun z => (c * uLat z + e * vLat z) * φ z * inner ℝ (outerNormal Ω z.2) w) =
        fun z => c * (uLat z * φ z * inner ℝ (outerNormal Ω z.2) w) +
          e * (vLat z * φ z * inner ℝ (outerNormal Ω z.2) w) := by
      funext z; ring
    have ag1 : Integrable (fun z => u z * fderiv ℝ φ z (0, w) + g z w * φ z)
        (domCylinderMeasure Ω μ T) := a1.add g1
    have ag2 : Integrable (fun z => v z * fderiv ℝ φ z (0, w) + k z w * φ z)
        (domCylinderMeasure Ω μ T) := a2.add g2
    rw [l1, integral_lincomb c e ag1 ag2, e1, e2, l2, integral_lincomb c e f1 f2]

theorem add (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h₁ : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h₂ : HasDomBV Ω μ T v k σ v0 vEnd vLat) :
    HasDomBV Ω μ T (fun z => u z + v z) (fun z => g z + k z) (τ + σ)
      (fun x => u0 x + v0 x) (fun x => uEnd x + vEnd x) (fun z => uLat z + vLat z) := by
  have := lincomb hC hbdd 1 1 h₁ h₂
  simpa using this

theorem smul (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (c : ℝ)
    (h₁ : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    HasDomBV Ω μ T (fun z => c * u z) (fun z => c • g z) (c • τ)
      (fun x => c * u0 x) (fun x => c * uEnd x) (fun z => c * uLat z) := by
  have := lincomb hC hbdd c 0 h₁ h₁
  simpa using this

theorem neg (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h₁ : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    HasDomBV Ω μ T (fun z => -u z) (fun z => -g z) (-τ)
      (fun x => -u0 x) (fun x => -uEnd x) (fun z => -uLat z) := by
  have := smul hC hbdd (-1) h₁
  simpa using this

theorem sub (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h₁ : HasDomBV Ω μ T u g τ u0 uEnd uLat) (h₂ : HasDomBV Ω μ T v k σ v0 vEnd vLat) :
    HasDomBV Ω μ T (fun z => u z - v z) (fun z => g z - k z) (τ - σ)
      (fun x => u0 x - v0 x) (fun x => uEnd x - vEnd x) (fun z => uLat z - vLat z) := by
  have := lincomb hC hbdd 1 (-1) h₁ h₂
  simpa [sub_eq_add_neg] using this

/-- **Adding a `C¹` function.** If `u` is of anisotropic bounded variation and `w` is of class
`C¹` on `ℝ × E`, then `u + w` is, with the classical data of `w` added: gradient
`g + ∂ₓw`, time measure `τ + ∂ₜw · Leb|_Q`, traces `u0 + w(0,·)`, `uEnd + w(T,·)`, `uLat + w`. -/
theorem add_contDiff (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {w : ℝ × E → ℝ} (hw : ContDiff ℝ 1 w) :
    HasDomBV Ω μ T (fun z => u z + w z)
      (fun z => g z + (fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (τ + (domCylinderMeasure Ω μ T).withDensityᵥ fun z => fderiv ℝ w z (1, 0))
      (fun x => u0 x + w (0, x)) (fun x => uEnd x + w (T, x)) (fun z => uLat z + w z) :=
  h.add hC hbdd (HasDomBV.of_contDiff hC hbdd hT hw)

end HasDomBV

end

end AnalysisBase.BoundedVariation
