/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierDerivatives

/-!
# The gradient formula for the half mollification

For `f` with a weak spatial derivative `g` on the half cylinder `(0,∞) × 𝕋ᵈ`,
`D_i (halfMollify K f) = halfMollify K g_i` at every point with positive time
(`main.tex` 2325–2329, `eq:Dupsilon_n.formula`).

* `HasWeakSpaceDerivHalf`: weak spatial derivative on `(0,∞) × 𝕋ᵈ`, tested against periodic `C¹`
  functions that vanish for large times;
* `fderiv_halfMollify_space`: the formula.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- `g` is the weak `i`-th spatial derivative of `f` on the half cylinder `(0,∞) × 𝕋ᵈ`: both are
integrable on every `(0,b) × 𝕋ᵈ`, and the integration by parts holds against every periodic `C¹`
test that vanishes at times `≥ b`, with no condition at the face `t = 0`. -/
def HasWeakSpaceDerivHalf (i : Fin d) (f g : ℝ × UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ b, Integrable f (cylinderMeasure d b)) ∧ (∀ b, Integrable g (cylinderMeasure d b)) ∧
    ∀ (b : ℝ) (φ : C1PeriodicTest d), (∀ p, b ≤ p.1 → φ p = 0) →
      (∫ z, g z * φ.toCylinder z ∂cylinderMeasure d b) =
        -(∫ z, f z * φ.spaceDeriv i z ∂cylinderMeasure d b)

theorem fderiv_shift_sub (K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z q : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w => K (w - z)) q = fderiv ℝ K (q - z) := by
  have : (fun w : ℝ × EuclideanSpace ℝ (Fin d) => K (w - z)) = fun w => K (w + (-z)) := by
    funext w; rw [sub_eq_add_neg]
  rw [this, fderiv_comp_add_right, sub_eq_add_neg]

theorem fderiv_eq_zero_of_eventually {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d)} (h : ∀ᶠ x in 𝓝 u, K x = 0) : fderiv ℝ K u = 0 := by
  have : K =ᶠ[𝓝 u] fun _ => (0 : ℝ) := h
  rw [this.fderiv_eq]
  simp

/-- The derivative of the kernel test is the periodization of the derivative of the kernel. -/
theorem fderiv_kernelTest {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) (z p v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (kernelTest hK hKc z) p v =
      periodizeX (fun w => fderiv ℝ K (w - z) v) p := by
  obtain ⟨R, hR⟩ := exists_space_radius_shift hKc z
  have hG : ContDiff ℝ ∞ (fun w => K (w - z)) := hK.comp (contDiff_id.sub contDiff_const)
  have h := fderiv_periodizeX hG hR p v
  simp only [fderiv_shift_sub] at h
  exact h

theorem kernelTest_eq_zero {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) {z : ℝ × EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hb : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), b - z.1 - 1 < v.1 → K v = 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (hp : b ≤ p.1) : kernelTest hK hKc z p = 0 := by
  rw [kernelTest_apply, periodizeX]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  exact hb _ (by simp only [Prod.fst_sub]; linarith)

/-- The derivative of `K` vanishes where `K` does, on an open set of times. -/
theorem fderiv_apply_shift_eq_zero {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} (hc : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), v.1 < c → K v = 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d)} (hu : u.1 < c) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ K u v = 0 := by
  have h : ∀ᶠ x in 𝓝 u, K x = 0 := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hu] with x hx
    exact hc x hx
  rw [fderiv_eq_zero_of_eventually h]; rfl

theorem fderiv_apply_shift_eq_zero' {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} (hc : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), c < v.1 → K v = 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d)} (hu : c < u.1) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ K u v = 0 := by
  have h : ∀ᶠ x in 𝓝 u, K x = 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hu] with x hx
    exact hc x hx
  rw [fderiv_eq_zero_of_eventually h]; rfl

/-- **Pairing of `f` with a derivative of the kernel**, on the cylinder, for a point with
positive time. -/
theorem integral_fderiv_kernel_eq {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (hKt : ∀ v, v.1 ≤ 0 → K v = 0)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 < z.1) {b : ℝ}
    (hb : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), b - z.1 - 1 < v.1 → K v = 0)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d b))
    (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∫ w, periodicLift f w * fderiv ℝ K (w - z) v =
      ∫ q, f q * fderiv ℝ (kernelTest hK hKc z) (cylinderSection d q) v
        ∂cylinderMeasure d b := by
  have hH : ContDiff ℝ ∞ (fun u => fderiv ℝ K u v) :=
    (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hHc : HasCompactSupport (fun u => fderiv ℝ K u v) :=
    HasCompactSupport.fderiv_apply (𝕜 := ℝ) hKc v
  have := integral_kernel_shift_eq hf hH hHc z
    (fun p hp => fderiv_apply_shift_eq_zero (c := 0) (fun u hu => hKt u hu.le)
      (by simp only [Prod.fst_sub]; linarith) v)
    (fun p hp => fderiv_apply_shift_eq_zero' (c := b - z.1 - 1) hb
      (by simp only [Prod.fst_sub]; linarith) v)
  rw [this]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [fderiv_kernelTest]

/-- **The gradient formula** (`main.tex` 2325–2329). If `g` is the weak `i`-th spatial derivative
of `f` on the half cylinder, then at every point `z` with `z.1 > 0`
`∂_i (halfMollify K f) z = halfMollify K g z`. -/
theorem fderiv_halfMollify_space {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) (hKt : ∀ v, v.1 ≤ 0 → K v = 0)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 < z.1) {b : ℝ}
    (hb : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), b - z.1 - 1 < v.1 → K v = 0)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hfl : LocallyIntegrable (periodicLift f) volume)
    (i : Fin d) (hw : HasWeakSpaceDerivHalf i f g) :
    fderiv ℝ (halfMollify K f) z (0, EuclideanSpace.single i 1) = halfMollify K g z := by
  obtain ⟨hfi, hgi, hweak⟩ := hw
  rw [fderiv_halfMollify_apply hK hKc hfl, integral_fderiv_kernel_eq hK hKc hKt hz hb (hfi b),
    halfMollify_eq_integral_test hK hKc hKt hz.le (fun v hv => hb v (by linarith)) (hgi b)]
  have := hweak b (kernelTest hK hKc z) (kernelTest_eq_zero hK hKc hb)
  rw [this]
  rfl

end

end AnalysisBase.BoundedVariation
