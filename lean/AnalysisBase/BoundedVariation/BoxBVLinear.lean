/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVDefs
import AnalysisBase.BoundedVariation.BoxBVUnique

/-!
# The linear structure of anisotropic bounded variation on the box cylinder

`HasBoxBV` is stable under linear combinations, with the gradient, the time measure and the three
traces combining linearly. Adding a function of class `C¹` up to the boundary is a special case.

* `HasBoxBV.lincomb`, `HasBoxBV.add`, `HasBoxBV.smul`, `HasBoxBV.neg`, `HasBoxBV.sub`.
* `HasBoxBV.add_contDiff`: `u + w` for `w` of class `C¹`, with the classical data of `w`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- An integrable function times a continuous function is integrable for a lateral face measure
of a box with `a ≤ b`. -/
theorem boxBV_integrable_face_mul_continuous {N : ℕ} {a b : Fin N → ℝ} (hab : a ≤ b) (T : ℝ)
    (i : Fin N) (upper : Bool) {f φ : ℝ × (Fin N → ℝ) → ℝ}
    (hf : Integrable f (boxLateralFaceMeasure a b T i upper)) (hφ : Continuous φ) :
    Integrable (fun z => f z * φ z) (boxLateralFaceMeasure a b T i upper) := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  refine hf.mul_bdd hφ.aestronglyMeasurable (c := C) ?_
  filter_upwards [boxLateralFaceMeasure_ae_mem a b T hab i upper] with z hz using hC z hz

namespace HasBoxBV

section Linear

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u v : ℝ × (Fin N → ℝ) → ℝ}
  {g k : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ σ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 v0 uEnd vEnd : (Fin N → ℝ) → ℝ} {uLat vLat : ℝ × (Fin N → ℝ) → ℝ}

private theorem integral_lincomb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f₁ f₂ : X → ℝ} (c e : ℝ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    ∫ x, (c * f₁ x + e * f₂ x) ∂μ = c * ∫ x, f₁ x ∂μ + e * ∫ x, f₂ x ∂μ := by
  rw [integral_add (h₁.const_mul c) (h₂.const_mul e), integral_const_mul, integral_const_mul]

/-- **Anisotropic bounded variation on the box cylinder is a linear condition.** The gradient,
time measure and traces of `c u + e v` are the same combinations of those of `u` and `v`. -/
theorem lincomb (hab : a ≤ b) (c e : ℝ) (h₁ : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h₂ : HasBoxBV a b T v k σ v0 vEnd vLat) :
    HasBoxBV a b T (fun z => c * u z + e * v z) (fun z i => c * g z i + e * k z i)
      (c • τ + e • σ) (fun x => c * u0 x + e * v0 x) (fun x => c * uEnd x + e * vEnd x)
      (fun z => c * uLat z + e * vLat z) := by
  refine ⟨(h₁.integrable_u.const_mul c).add (h₂.integrable_u.const_mul e),
    fun i => ((h₁.integrable_g i).const_mul c).add ((h₂.integrable_g i).const_mul e), ?_,
    (h₁.integrable_u0.const_mul c).add (h₂.integrable_u0.const_mul e),
    (h₁.integrable_uEnd.const_mul c).add (h₂.integrable_uEnd.const_mul e),
    (h₁.integrable_uLat.const_mul c).add (h₂.integrable_uLat.const_mul e), ?_, ?_⟩
  · intro A hA hd
    simp [h₁.carried A hA hd, h₂.carried A hA hd]
  · intro φ hφ
    have hc : Continuous φ := hφ.continuous
    have i1 := h₁.integrable_test hc
    have i2 := h₂.integrable_test hc
    have e1 := h₁.green_time φ hφ
    have e2 := h₂.green_time φ hφ
    have a1 := h₁.integrable_u_mul_fderiv hφ (1, 0)
    have a2 := h₂.integrable_u_mul_fderiv hφ (1, 0)
    have hT : Continuous fun x : Fin N → ℝ => φ (T, x) := hc.comp (Continuous.prodMk_right T)
    have h0 : Continuous fun x : Fin N → ℝ => φ (0, x) := hc.comp (Continuous.prodMk_right 0)
    have b1 := boxBV_integrable_box_mul_continuous a b h₁.integrable_uEnd hT
    have b2 := boxBV_integrable_box_mul_continuous a b h₂.integrable_uEnd hT
    have b3 := boxBV_integrable_box_mul_continuous a b h₁.integrable_u0 h0
    have b4 := boxBV_integrable_box_mul_continuous a b h₂.integrable_u0 h0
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
  · intro φ hφ i
    have hc : Continuous φ := hφ.continuous
    have e1 := h₁.green_space φ hφ i
    have e2 := h₂.green_space φ hφ i
    have a1 := h₁.integrable_u_mul_fderiv hφ (0, Pi.single i 1)
    have a2 := h₂.integrable_u_mul_fderiv hφ (0, Pi.single i 1)
    have g1 := boxBV_integrable_mul_continuous a b T (h₁.integrable_g i) hc
    have g2 := boxBV_integrable_mul_continuous a b T (h₂.integrable_g i) hc
    have f1 := boxBV_integrable_face_mul_continuous hab T i true
      (h₁.integrable_uLat_face i true) hc
    have f2 := boxBV_integrable_face_mul_continuous hab T i true
      (h₂.integrable_uLat_face i true) hc
    have f3 := boxBV_integrable_face_mul_continuous hab T i false
      (h₁.integrable_uLat_face i false) hc
    have f4 := boxBV_integrable_face_mul_continuous hab T i false
      (h₂.integrable_uLat_face i false) hc
    have l1 : (fun z => (c * u z + e * v z) * fderiv ℝ φ z (0, Pi.single i 1) +
        (c * g z i + e * k z i) * φ z) =
        fun z => c * (u z * fderiv ℝ φ z (0, Pi.single i 1) + g z i * φ z) +
          e * (v z * fderiv ℝ φ z (0, Pi.single i 1) + k z i * φ z) := by
      funext z; ring
    have l2 : (fun z => (c * uLat z + e * vLat z) * φ z) =
        fun z => c * (uLat z * φ z) + e * (vLat z * φ z) := by
      funext z; ring
    have ag1 : Integrable (fun z => u z * fderiv ℝ φ z (0, Pi.single i 1) + g z i * φ z)
        (boxCylinderMeasure a b T) := a1.add g1
    have ag2 : Integrable (fun z => v z * fderiv ℝ φ z (0, Pi.single i 1) + k z i * φ z)
        (boxCylinderMeasure a b T) := a2.add g2
    rw [l1, integral_lincomb c e ag1 ag2, e1, e2, l2, integral_lincomb c e f1 f2,
      integral_lincomb c e f3 f4]
    ring

theorem add (hab : a ≤ b) (h₁ : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h₂ : HasBoxBV a b T v k σ v0 vEnd vLat) :
    HasBoxBV a b T (fun z => u z + v z) (fun z i => g z i + k z i) (τ + σ)
      (fun x => u0 x + v0 x) (fun x => uEnd x + vEnd x) (fun z => uLat z + vLat z) := by
  have := lincomb hab 1 1 h₁ h₂
  simpa using this

theorem smul (hab : a ≤ b) (c : ℝ) (h₁ : HasBoxBV a b T u g τ u0 uEnd uLat) :
    HasBoxBV a b T (fun z => c * u z) (fun z i => c * g z i) (c • τ)
      (fun x => c * u0 x) (fun x => c * uEnd x) (fun z => c * uLat z) := by
  have := lincomb hab c 0 h₁ h₁
  simpa using this

theorem neg (hab : a ≤ b) (h₁ : HasBoxBV a b T u g τ u0 uEnd uLat) :
    HasBoxBV a b T (fun z => -u z) (fun z i => -g z i) (-τ)
      (fun x => -u0 x) (fun x => -uEnd x) (fun z => -uLat z) := by
  have := smul hab (-1) h₁
  simpa using this

theorem sub (hab : a ≤ b) (h₁ : HasBoxBV a b T u g τ u0 uEnd uLat)
    (h₂ : HasBoxBV a b T v k σ v0 vEnd vLat) :
    HasBoxBV a b T (fun z => u z - v z) (fun z i => g z i - k z i) (τ - σ)
      (fun x => u0 x - v0 x) (fun x => uEnd x - vEnd x) (fun z => uLat z - vLat z) := by
  have := lincomb hab 1 (-1) h₁ h₂
  simpa [sub_eq_add_neg] using this

end Linear

/-- **Adding a `C¹` function.** If `u` is of anisotropic bounded variation and `w` is of class
`C¹` on `ℝ × ℝᴺ`, then `u + w` is, with the classical data of `w` added: gradient
`g + ∇ₓ w`, time measure `τ + ∂ₜw dx dt`, traces `u0 + w(0,·)`, `uEnd + w(T,·)`,
`uLat + w`. -/
theorem add_contDiff {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ} (hab : ∀ i, a i < b i)
    (hT : 0 ≤ T) {u : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {g : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {τ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))} {u0 uEnd : (Fin (n + 1) → ℝ) → ℝ}
    {uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ} (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    {w : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) :
    HasBoxBV a b T (fun z => u z + w z)
      (fun z i => g z i + fderiv ℝ w z (0, Pi.single i 1))
      (τ + (boxCylinderMeasure a b T).withDensityᵥ fun z => fderiv ℝ w z (1, 0))
      (fun x => u0 x + w (0, x)) (fun x => uEnd x + w (T, x)) (fun z => uLat z + w z) :=
  h.add (fun i => (hab i).le) (HasBoxBV.of_contDiff hab hT hw)

end HasBoxBV

end

end AnalysisBase.BoundedVariation
