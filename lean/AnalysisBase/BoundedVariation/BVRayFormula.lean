/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# The fundamental theorem of calculus along rays

Evans–Gariepy, revised edition, proof of Theorem 6.1, Steps 2 and 3 (p. 258): for a `C¹` function
`u` (the mollification `f^ε`), the formula `u(y) = u(x) + ∫₀¹ Du(x + s(y - x)) · (y - x) ds`,
its integral against a test function `φ`, and the change of variables `z = x + s(y - x)` that
turns `∫ φ(y) [Du(x + s(y - x)) - ℓ] · (y - x) dy` into the printed `(⋆)`,
`s^{-n-1} ∫ φ((z - x)/s) [Du(z) - ℓ] · (z - x) dz`.

## Main results

* `sub_eq_integral_ray`: the formula along a ray.
* `integral_mul_sub_eq_integral_ray`: Fubini, the first equality of `(⋆)`.
* `integral_homothety`, `lintegral_homothety`: the change of variables `z = x + s (y - x)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The fundamental theorem of calculus along the ray from `x` to `y`. -/
theorem sub_eq_integral_ray {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (x y : E d) :
    u y - u x = ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ u (x + s • (y - x)) (y - x) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • (y - x)))
      (fderiv ℝ u (x + s • (y - x)) (y - x)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    exact ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s h1
  have hcont : Continuous (fun s : ℝ => fderiv ℝ u (x + s • (y - x)) (y - x)) :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hderiv s) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at this
  simpa using this.symm

/-- The first equality of `(⋆)` (Evans–Gariepy, p. 258): the integral against `φ` of
`u(y) - u(x) - ℓ · (y - x)` is the integral over `s` of the integrals against `φ` of
`[Du(x + s(y - x)) - ℓ] · (y - x)`. -/
theorem integral_mul_sub_eq_integral_ray {u : E d → ℝ} (hu : ContDiff ℝ 1 u) {φ : E d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (ℓ x : E d) :
    ∫ y, φ y * (u y - u x - inner ℝ ℓ (y - x)) =
      ∫ s in Ioc (0 : ℝ) 1,
        ∫ y, φ y * (fderiv ℝ u (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x)) := by
  set F : E d → ℝ → ℝ := fun y s =>
    φ y * (fderiv ℝ u (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have := hu.continuous_fderiv one_ne_zero
    simp only [hF, Function.uncurry]
    fun_prop
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hK : IsCompact (tsupport φ ×ˢ Icc (0 : ℝ) 1) := hφc.isCompact.prod isCompact_Icc
    have h1 : IntegrableOn (Function.uncurry F) (tsupport φ ×ˢ Icc (0 : ℝ) 1)
        (volume.prod volume) := hFc.continuousOn.integrableOn_compact hK
    have h2 : IntegrableOn (Function.uncurry F) (univ ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) := by
      refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) ?_
      rintro ⟨y, s⟩ ⟨⟨-, hs⟩, hy⟩
      have : y ∉ tsupport φ := fun hy' => hy ⟨hy', Ioc_subset_Icc_self hs⟩
      simp [hF, image_eq_zero_of_notMem_tsupport this]
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    exact h2
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hF]
  have hcont : Continuous (fun s : ℝ => fderiv ℝ u (x + s • (y - x)) (y - x)) :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have hI : IntegrableOn (fun s : ℝ => fderiv ℝ u (x + s • (y - x)) (y - x)) (Ioc (0 : ℝ) 1) :=
    (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  rw [integral_const_mul, integral_sub hI (integrableOn_const (by simp)), ← sub_eq_integral_ray hu]
  simp

/-- The change of variables `z = x + s (y - x)` for the integral. -/
theorem integral_homothety (x : E d) {s : ℝ} (hs : 0 < s) (H : E d → ℝ) :
    ∫ y, H (x + s • (y - x)) = (s ^ d)⁻¹ * ∫ z, H z := by
  rw [show (∫ y, H (x + s • (y - x))) = ∫ t, H (x + s • t) from
      integral_sub_right_eq_self (fun t => H (x + s • t)) x,
    Measure.integral_comp_smul (μ := (volume : Measure (E d))) (fun t => H (x + t)) s,
    integral_add_left_eq_self (μ := (volume : Measure (E d))) (fun t => H t) x,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]

/-- The change of variables `z = x + s (y - x)` for the lower integral. -/
theorem lintegral_homothety (x : E d) {s : ℝ} (hs : 0 < s) {H : E d → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ y, H (x + s • (y - x)) = ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ z, H z := by
  rw [show (∫⁻ y, H (x + s • (y - x))) = ∫⁻ t, H (x + s • t) from
    lintegral_sub_right_eq_self (fun t => H (x + s • t)) x]
  have hm : Measurable (fun t : E d => H (x + t)) := hH.comp (measurable_const_add x)
  have h1 : ∫⁻ t, H (x + s • t) = ∫⁻ t, (fun t : E d => H (x + t)) (s • t) := rfl
  rw [h1, ← lintegral_map hm (measurable_const_smul s), Measure.map_addHaar_smul volume hs.ne',
    lintegral_smul_measure, lintegral_add_left_eq_self (μ := (volume : Measure (E d))) 
      (fun t => H t) x, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]

end AnalysisBase.BoundedVariation
