/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVMollifiedLimits
import AnalysisBase.BoundedVariation.BVRayFormula
import AnalysisBase.BoundedVariation.BVMollifiedDerivative
import AnalysisBase.BoundedVariation.BVMollifiedKernel

/-!
# The pairing of the mollified derivative with the field `φ((z - x)/s)(z - x)`

Evans–Gariepy, revised edition, proof of Theorem 6.1, Step 3 (pp. 258–259): the quantity
`g_ε(s) = ∫_{B(rs)} φ(z/s) Df^ε(z) · z dz` and its limit as `ε → 0`, with `x` in place of `0`.

For `φ ∈ C¹_c(B(x, r))` the vector field `Ψ_s(z) = φ(x + (z - x)/s) (z - x)` belongs to
`C¹_c(B(x, rs); ℝⁿ)`, and for a function `u` with derivative `D`,
`∫ φ(y) [D(x + s(y - x)) - ℓ] · (y - x) dy = s^{-n-1} ∫ [D(z) Ψ_s(z) - ℓ · Ψ_s(z)] dz`.

## Main results

* `rayField`, with its smoothness and support.
* `integral_ray_eq`: the second equality of `(⋆)` (p. 258).
* `BVDecomp.tendsto_ray_integral`: the limit `ε → 0` of `(⋆)`'s integrand (p. 259).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ} {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

/-- The field `Ψ_s(z) = φ(x + (z - x)/s) (z - x)` of the printed proof (with `x` for `0`). -/
noncomputable def rayField (φ : E d → ℝ) (x : E d) (s : ℝ) (z : E d) : E d :=
  φ (x + s⁻¹ • (z - x)) • (z - x)

section RayField

variable {φ : E d → ℝ} {x : E d} {r s : ℝ}

theorem contDiff_rayField (hφ : ContDiff ℝ 1 φ) (s : ℝ) : ContDiff ℝ 1 (rayField φ x s) := by
  unfold rayField
  have h1 : ContDiff ℝ 1 (fun z : E d => x + s⁻¹ • (z - x)) := by fun_prop
  have h2 : ContDiff ℝ 1 (fun z : E d => z - x) := by fun_prop
  exact (hφ.comp h1).smul h2

theorem rayField_eq_zero (htφ : tsupport φ ⊆ ball x r) (hs : 0 < s) {z : E d}
    (hz : r * s ≤ ‖z - x‖) : rayField φ x s z = 0 := by
  unfold rayField
  have : φ (x + s⁻¹ • (z - x)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := mem_ball_iff_norm.1 (htφ h)
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hs.le] at h1
    rw [inv_mul_lt_iff₀ hs] at h1
    linarith
  rw [this, zero_smul]

theorem hasCompactSupport_rayField (htφ : tsupport φ ⊆ ball x r) (hs : 0 < s) :
    HasCompactSupport (rayField φ x s) := by
  refine HasCompactSupport.intro (isCompact_closedBall x (r * s)) fun z hz => ?_
  refine rayField_eq_zero htφ hs ?_
  rw [mem_closedBall_iff_norm, not_le] at hz
  exact hz.le

theorem norm_rayField_le (htφ : tsupport φ ⊆ ball x r) (hφ1 : ∀ y, |φ y| ≤ 1) (hr : 0 < r)
    (hs : 0 < s)
    (z : E d) : ‖rayField φ x s z‖ ≤ r * s := by
  by_cases hz : r * s ≤ ‖z - x‖
  · rw [rayField_eq_zero htφ hs hz, norm_zero]
    positivity
  · unfold rayField
    rw [norm_smul, Real.norm_eq_abs]
    calc |φ (x + s⁻¹ • (z - x))| * ‖z - x‖ ≤ 1 * ‖z - x‖ :=
          mul_le_mul_of_nonneg_right (hφ1 _) (norm_nonneg _)
      _ ≤ r * s := by linarith [not_le.1 hz]

end RayField

/-- The second equality of `(⋆)` (Evans–Gariepy, p. 258): the change of variables
`z = x + s (y - x)` in `∫ φ(y) [D(x + s(y - x)) - ℓ] · (y - x) dy`. -/
theorem integral_ray_eq (x : E d) {s : ℝ} (hs : 0 < s) (φ : E d → ℝ)
    (D : E d → E d →L[ℝ] ℝ) (ℓ : E d) :
    ∫ y, φ y * (D (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x)) =
      (s ^ d)⁻¹ * (s⁻¹ * ∫ z, (D z (rayField φ x s z) - inner ℝ ℓ (rayField φ x s z))) := by
  set H : E d → ℝ := fun z => φ (x + s⁻¹ • (z - x)) *
    (D z (s⁻¹ • (z - x)) - inner ℝ ℓ (s⁻¹ • (z - x))) with hH
  have ha : ∀ y, φ y * (D (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x)) =
      H (x + s • (y - x)) := by
    intro y
    simp only [hH, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hc : ∀ z, H z = s⁻¹ * (D z (rayField φ x s z) - inner ℝ ℓ (rayField φ x s z)) := by
    intro z
    simp only [hH, rayField, map_smul, smul_eq_mul, inner_smul_right]
    field_simp
  simp_rw [ha]
  rw [integral_homothety x hs H]
  simp_rw [hc]
  rw [integral_const_mul]

/-- The pairing of a continuous field with compact support and a locally integrable field is
integrable. -/
theorem integrable_inner_of_locallyIntegrable {Ψ g : E d → E d} (hΨ : Continuous Ψ)
    (hΨc : HasCompactSupport Ψ) (hg : LocallyIntegrable g volume) :
    Integrable (fun z => inner ℝ (Ψ z) (g z)) volume := by
  obtain ⟨C, hC⟩ := hΨc.exists_bound_of_continuous hΨ
  have hK : IsCompact (tsupport Ψ) := hΨc
  have h1 : Integrable ((tsupport Ψ).indicator fun z => C * ‖g z‖) volume :=
    (integrable_indicator_iff hK.measurableSet).2 ((hg.integrableOn_isCompact hK).norm.const_mul C)
  refine h1.mono' (hΨ.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ tsupport Ψ
  · rw [indicator_of_mem hz]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))
  · simp [image_eq_zero_of_notMem_tsupport hz, indicator_of_notMem hz]

theorem BVDecomp.contDiff_convolution_molSeq (h : BVDecomp f μ σ g N) (n : ℕ) :
    ContDiff ℝ 1 (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) :=
  ((hasCompactSupport_molKer _).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    h.hfloc (contDiff_top_molKer _)).of_le (by exact_mod_cast le_top)

/-- **The limit `ε → 0` of the integrand of `(⋆)`** (Evans–Gariepy, p. 259, the display
`g_ε(s) → ∫ φ(z/s) z · d[Df]`, split into the parts on `ℒⁿ` and on `[Df]_s`). -/
theorem BVDecomp.tendsto_ray_integral (h : BVDecomp f μ σ g N) {φ : E d → ℝ}
    (hφ : ContDiff ℝ 1 φ) {x : E d} {r : ℝ} (htφ : tsupport φ ⊆ ball x r) {s : ℝ}
    (hs : 0 < s) (ℓ : E d) :
    Tendsto (fun n : ℕ => ∫ y, φ y * (fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        molSeq d n) (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x))) atTop
      (𝓝 ((s ^ d)⁻¹ * (s⁻¹ * ((∫ z, inner ℝ (rayField φ x s z) (g z - ℓ)) +
        ∫ z in N, inner ℝ (rayField φ x s z) (σ z) ∂μ)))) := by
  set Ψ := rayField φ x s with hΨdef
  have hΨ1 : ContDiff ℝ 1 Ψ := contDiff_rayField hφ s
  have hΨc : HasCompactSupport Ψ := hasCompactSupport_rayField htφ hs
  have hΨcont : Continuous Ψ := hΨ1.continuous
  refine Tendsto.congr (fun n => (integral_ray_eq x hs φ (fun z => fderiv ℝ
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) z) ℓ).symm)
    (Tendsto.const_mul _ (Tendsto.const_mul _ ?_))
  have hdivc : Continuous (div Ψ) := continuous_div hΨ1
  have hdivcs : HasCompactSupport (div Ψ) := hasCompactSupport_div hΨc
  -- the integrals of the pieces
  have hB : Integrable (fun z => inner ℝ ℓ (Ψ z)) volume :=
    (continuous_const.inner hΨcont).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hΨc (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]))
  have hA : ∀ n : ℕ, Integrable (fun z => fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      molSeq d n) z (Ψ z)) volume := by
    intro n
    have := (h.contDiff_convolution_molSeq n).continuous_fderiv one_ne_zero
    exact (this.clm_apply hΨcont).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hΨc (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]))
  have hg' : Integrable (fun z => inner ℝ (Ψ z) (g z)) volume :=
    integrable_inner_of_locallyIntegrable hΨcont hΨc h.hg
  have hℓ : Integrable (fun z => inner ℝ (Ψ z) ℓ) volume := by
    simpa [real_inner_comm] using hB
  have hsplit : ∀ n : ℕ, ∫ z, (fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) z
      (Ψ z) - inner ℝ ℓ (Ψ z)) =
      -(∫ z, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) z * div Ψ z) -
        ∫ z, inner ℝ ℓ (Ψ z) := by
    intro n
    rw [integral_sub (hA n) hB, integral_fderiv_apply_eq_neg (h.contDiff_convolution_molSeq n)
      hΨ1 hΨc]
  refine Tendsto.congr (fun n => (hsplit n).symm) ?_
  have hlim := tendsto_integral_mul_convolution h.hfloc hdivc hdivcs
  have hlim' : Tendsto (fun n : ℕ => ∫ z, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      molSeq d n) z * div Ψ z) atTop (𝓝 (∫ z, f z * div Ψ z)) := by
    simpa [mul_comm] using hlim
  have hval : -(∫ z, f z * div Ψ z) - ∫ z, inner ℝ ℓ (Ψ z) =
      (∫ z, inner ℝ (Ψ z) (g z - ℓ)) + ∫ z in N, inner ℝ (Ψ z) (σ z) ∂μ := by
    rw [h.hrep Ψ hΨ1 hΨc, neg_neg, h.integral_inner_eq hΨcont hΨc]
    have e : ∫ z, inner ℝ (Ψ z) (g z - ℓ) =
        (∫ z, inner ℝ (Ψ z) (g z)) - ∫ z, inner ℝ ℓ (Ψ z) := by
      rw [← integral_sub hg' hB]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [inner_sub_right]
      rw [real_inner_comm ℓ (Ψ z)]
    rw [e]
    ring
  rw [← hval]
  exact (hlim'.neg).sub_const _

theorem measurable_kernelMass (hμ : IsFiniteMeasureOnCompacts μ) {η : E d → ℝ}
    (hη : Continuous η) : Measurable (kernelMass η μ) := by
  unfold kernelMass
  exact Measurable.lintegral_prod_right' (f := fun p : E d × E d => ENNReal.ofReal (η (p.1 - p.2)))
    ((hη.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal)

/-- The change of variables for the kernel mass over a ball (the second line of the display on
p. 259 from the printed `(⋆)`). -/
theorem lintegral_kernelMass_homothety {K : E d → ℝ≥0∞} (hK : Measurable K) (x : E d) {r s : ℝ}
    (hs : 0 < s) :
    ∫⁻ y in closedBall x r, K (x + s • (y - x)) =
      ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ z in closedBall x (r * s), K z := by
  have h1 : ∀ y, (closedBall x r).indicator (fun y => K (x + s • (y - x))) y =
      (closedBall x (r * s)).indicator K (x + s • (y - x)) := by
    intro y
    by_cases hy : y ∈ closedBall x r
    · have : x + s • (y - x) ∈ closedBall x (r * s) := by
        rw [mem_closedBall_iff_norm] at hy ⊢
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
        nlinarith
      rw [indicator_of_mem hy, indicator_of_mem this]
    · have : x + s • (y - x) ∉ closedBall x (r * s) := by
        rw [mem_closedBall_iff_norm] at hy ⊢
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
        intro h
        exact hy (by nlinarith)
      rw [indicator_of_notMem hy, indicator_of_notMem this]
  rw [← lintegral_indicator measurableSet_closedBall]
  simp_rw [h1]
  rw [lintegral_homothety x hs (hK.indicator measurableSet_closedBall),
    lintegral_indicator measurableSet_closedBall]

theorem ballVol_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ballVol d (r * s) = ENNReal.ofReal (s ^ d) * ballVol d r := by
  unfold ballVol
  rw [volume_closedBall_eq 0 (mul_nonneg hr hs), volume_closedBall_eq 0 hr, mul_pow,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- **The bound `|g_ε(s)| / s^{n+1} ≤ C`** (Evans–Gariepy, p. 259, the display after
"Furthermore"), uniformly for `0 < s ≤ 1` and `ε = 1/(n+1) ≤ r`, at a point where
`μ(B(x,t)) ≤ A ℒⁿ(B(t))` for `t ≤ ρ₀`, `2r ≤ ρ₀`. -/
theorem BVDecomp.enorm_ray_integral_le (h : BVDecomp f μ σ g N) {φ : E d → ℝ}
    (hφ1 : ∀ y, |φ y| ≤ 1) {x : E d} {r : ℝ} (hr : 0 < r) (htφ : tsupport φ ⊆ ball x r)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ℓ : E d) {A : ℝ≥0∞} {ρ₀ : ℝ}
    (hA : ∀ t : ℝ, 0 < t → t ≤ ρ₀ → μ (closedBall x t) ≤ A * ballVol d t) (hρ₀ : 2 * r ≤ ρ₀)
    (n : ℕ) (hn : 1 / ((n : ℝ) + 1) ≤ r) :
    ‖∫ y, φ y * (fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n)
        (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x))‖ₑ ≤
      ENNReal.ofReal r * (4 ^ d * A * ballVol d r) + ‖ℓ‖ₑ * ENNReal.ofReal r * ballVol d r := by
  have hμ := h.isFiniteMeasureOnCompacts
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hεdef
  have hε : 0 < ε := by positivity
  set K : E d → ℝ≥0∞ := kernelMass (molKer d ε) μ with hKdef
  have hKm : Measurable K := measurable_kernelMass hμ (continuous_molKer ε)
  set u := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n with hu
  have hpt : ∀ y : E d, ‖φ y * (fderiv ℝ u (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x))‖ₑ ≤
      (closedBall x r).indicator
        (fun y => ENNReal.ofReal r * K (x + s • (y - x)) + ‖ℓ‖ₑ * ENNReal.ofReal r) y := by
    intro y
    by_cases hy : y ∈ closedBall x r
    · rw [indicator_of_mem hy]
      have hyx : ‖y - x‖ₑ ≤ ENNReal.ofReal r := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by rw [mem_closedBall_iff_norm] at hy; exact hy)
      have h1 : ‖φ y‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        simpa using ENNReal.ofReal_le_ofReal (hφ1 y)
      have h2 := h.enorm_fderiv_convolution_le (contDiff_molKer ε) (hasCompactSupport_molKer ε)
        (molKer_nonneg ε) (x + s • (y - x)) (y - x)
      have h3 : ‖inner ℝ ℓ (y - x)‖ₑ ≤ ‖ℓ‖ₑ * ‖y - x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      calc ‖φ y * (fderiv ℝ u (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x))‖ₑ
          = ‖φ y‖ₑ * ‖fderiv ℝ u (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x)‖ₑ := enorm_mul _ _
        _ ≤ 1 * (‖fderiv ℝ u (x + s • (y - x)) (y - x)‖ₑ + ‖inner ℝ ℓ (y - x)‖ₑ) := by
            gcongr; exact enorm_sub_le
        _ ≤ ‖y - x‖ₑ * K (x + s • (y - x)) + ‖ℓ‖ₑ * ‖y - x‖ₑ := by
            rw [one_mul]; gcongr
        _ ≤ ENNReal.ofReal r * K (x + s • (y - x)) + ‖ℓ‖ₑ * ENNReal.ofReal r := by gcongr
    · rw [indicator_of_notMem hy]
      have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hh =>
        hy (ball_subset_closedBall (htφ hh))
      simp [this]
  have hI : ‖∫ y, φ y * (fderiv ℝ u (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x))‖ₑ ≤
      ∫⁻ y, (closedBall x r).indicator
        (fun y => ENNReal.ofReal r * K (x + s • (y - x)) + ‖ℓ‖ₑ * ENNReal.ofReal r) y :=
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hpt)
  refine hI.trans ?_
  rw [lintegral_indicator measurableSet_closedBall, lintegral_add_right _ measurable_const,
    lintegral_const_mul _
      (show Measurable (fun a : E d => K (x + s • (a - x))) from hKm.comp (by fun_prop)),
    lintegral_const, Measure.restrict_apply_univ,
    lintegral_kernelMass_homothety hKm x hs]
  have hker := lintegral_kernelMass_molKer_le hμ hA (ρ := r * s) (ε := ε) (by positivity) hε
    (by nlinarith)
  rw [ballVol_mul hr.le hs.le] at hker
  have hmain : ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ z in closedBall x (r * s), K z ≤
      4 ^ d * A * ballVol d r := by
    calc ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ z in closedBall x (r * s), K z
        ≤ ENNReal.ofReal ((s ^ d)⁻¹) * (4 ^ d * A * (ENNReal.ofReal (s ^ d) * ballVol d r)) :=
          mul_le_mul' le_rfl hker
      _ = 4 ^ d * A * ballVol d r := by
          rw [mul_left_comm (4 ^ d * A), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (by positivity)]
          simp [mul_comm, mul_assoc, mul_left_comm]
  have hvol : volume (closedBall x r) = ballVol d r := Measure.addHaar_closedBall_center _ _ _
  rw [hvol]
  exact add_le_add (mul_le_mul' le_rfl hmain) le_rfl

/-- **The estimate of the limit of `(⋆)`'s integrand** (Evans–Gariepy, p. 260, first line of
Step 4): `|J_0(s)| ≤ r ℒⁿ(B(r)) · 2δ`, when the averages of `|g - ℓ|` over `B(x, rs)` and of
`μ ⌞ N` are at most `δ`. -/
theorem BVDecomp.enorm_limit_le (h : BVDecomp f μ σ g N) {φ : E d → ℝ}
    (hφ1 : ∀ y, |φ y| ≤ 1) {x : E d} {r : ℝ} (hr : 0 < r) (htφ : tsupport φ ⊆ ball x r)
    {s : ℝ} (hs : 0 < s) (ℓ : E d) {δ : ℝ≥0∞}
    (hδ1 : ∫⁻ z in closedBall x (r * s), ‖g z - ℓ‖ₑ ≤ δ * ballVol d (r * s))
    (hδ2 : μ (closedBall x (r * s) ∩ N) ≤ δ * ballVol d (r * s)) :
    ‖(s ^ d)⁻¹ * (s⁻¹ * ((∫ z, inner ℝ (rayField φ x s z) (g z - ℓ)) +
        ∫ z in N, inner ℝ (rayField φ x s z) (σ z) ∂μ))‖ₑ ≤
      ENNReal.ofReal r * (2 * δ * ballVol d r) := by
  set Ψ := rayField φ x s with hΨ
  have hΨb : ∀ z, ‖Ψ z‖ₑ ≤ ENNReal.ofReal (r * s) := fun z => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_rayField_le htφ hφ1 hr hs z)
  have hΨ0 : ∀ z, z ∉ closedBall x (r * s) → Ψ z = 0 := fun z hz =>
    rayField_eq_zero htφ hs (by rw [mem_closedBall_iff_norm, not_le] at hz; exact hz.le)
  have hB : MeasurableSet (closedBall x (r * s)) := measurableSet_closedBall
  -- the absolutely continuous part
  have h1 : ‖∫ z, inner ℝ (Ψ z) (g z - ℓ)‖ₑ ≤
      ENNReal.ofReal (r * s) * ∫⁻ z in closedBall x (r * s), ‖g z - ℓ‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ z, ‖inner ℝ (Ψ z) (g z - ℓ)‖ₑ
        ≤ ∫⁻ z, ENNReal.ofReal (r * s) * (closedBall x (r * s)).indicator
            (fun z => ‖g z - ℓ‖ₑ) z := ?_
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hB]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ closedBall x (r * s)
    · rw [indicator_of_mem hz]
      have : ‖inner ℝ (Ψ z) (g z - ℓ)‖ₑ ≤ ‖Ψ z‖ₑ * ‖g z - ℓ‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      exact this.trans (mul_le_mul' (hΨb z) le_rfl)
    · rw [indicator_of_notMem hz, hΨ0 z hz]; simp
  -- the singular part
  have h2 : ‖∫ z in N, inner ℝ (Ψ z) (σ z) ∂μ‖ₑ ≤
      ENNReal.ofReal (r * s) * μ (closedBall x (r * s) ∩ N) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ z in N, ‖inner ℝ (Ψ z) (σ z)‖ₑ ∂μ
        ≤ ∫⁻ z in N, (closedBall x (r * s)).indicator (fun _ => ENNReal.ofReal (r * s)) z ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae h.hσ] with z hz
          by_cases hzB : z ∈ closedBall x (r * s)
          · rw [indicator_of_mem hzB, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
              (by rw [hz, mul_one]; exact norm_rayField_le htφ hφ1 hr hs z))
          · rw [indicator_of_notMem hzB, hΨ0 z hzB]; simp
      _ = ENNReal.ofReal (r * s) * μ (closedBall x (r * s) ∩ N) := by
          rw [lintegral_indicator_const hB, Measure.restrict_apply hB, mul_comm]
  have hsum : ‖(∫ z, inner ℝ (Ψ z) (g z - ℓ)) + ∫ z in N, inner ℝ (Ψ z) (σ z) ∂μ‖ₑ ≤
      ENNReal.ofReal (r * s) * (2 * δ * ballVol d (r * s)) := by
    calc _ ≤ ‖∫ z, inner ℝ (Ψ z) (g z - ℓ)‖ₑ + ‖∫ z in N, inner ℝ (Ψ z) (σ z) ∂μ‖ₑ :=
          enorm_add_le _ _
      _ ≤ ENNReal.ofReal (r * s) * (δ * ballVol d (r * s)) +
          ENNReal.ofReal (r * s) * (δ * ballVol d (r * s)) :=
          add_le_add (h1.trans (mul_le_mul' le_rfl hδ1)) (h2.trans (mul_le_mul' le_rfl hδ2))
      _ = _ := by ring
  rw [enorm_mul, enorm_mul]
  have e1 : ‖(s ^ d)⁻¹‖ₑ = ENNReal.ofReal ((s ^ d)⁻¹) := by
    rw [Real.enorm_eq_ofReal (by positivity)]
  have e2 : ‖s⁻¹‖ₑ = ENNReal.ofReal s⁻¹ := by rw [Real.enorm_eq_ofReal (by positivity)]
  rw [e1, e2]
  rw [ballVol_mul hr.le hs.le] at hsum
  calc ENNReal.ofReal ((s ^ d)⁻¹) * (ENNReal.ofReal s⁻¹ * _)
      ≤ ENNReal.ofReal ((s ^ d)⁻¹) * (ENNReal.ofReal s⁻¹ *
        (ENNReal.ofReal (r * s) * (2 * δ * (ENNReal.ofReal (s ^ d) * ballVol d r)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hsum)
    _ = ENNReal.ofReal r * (2 * δ * ballVol d r) := by
        have h3 : ENNReal.ofReal ((s ^ d)⁻¹) * ENNReal.ofReal (s ^ d) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity)]; simp
        have h4 : ENNReal.ofReal s⁻¹ * ENNReal.ofReal s = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs.ne']; simp
        rw [ENNReal.ofReal_mul hr.le]
        calc ENNReal.ofReal ((s ^ d)⁻¹) * (ENNReal.ofReal s⁻¹ * (ENNReal.ofReal r *
              ENNReal.ofReal s * (2 * δ * (ENNReal.ofReal (s ^ d) * ballVol d r))))
            = (ENNReal.ofReal ((s ^ d)⁻¹) * ENNReal.ofReal (s ^ d)) *
              (ENNReal.ofReal s⁻¹ * ENNReal.ofReal s) *
              (ENNReal.ofReal r * (2 * δ * ballVol d r)) := by ring
          _ = _ := by rw [h3, h4]; simp

end AnalysisBase.BoundedVariation
