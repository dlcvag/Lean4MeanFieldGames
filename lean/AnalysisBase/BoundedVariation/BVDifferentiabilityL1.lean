/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVMollifiedPairing
import AnalysisBase.BoundedVariation.BVDifferentiabilityGoodPoints
import AnalysisBase.BoundedVariation.BVDuality

/-!
# The `L¹` form of Theorem 6.1: Steps 3 and 4 against a test function

Evans–Gariepy, revised edition, proof of Theorem 6.1, Steps 3 and 4 (pp. 258–260).

For a test function `φ ∈ C¹_c(B(x, r))` with `|φ| ≤ 1`, at a good point `x`, the printed text
shows

`⨍_{B(r)} φ(y) (f(y) - f(x) - Df(x) · (y - x)) dy ≤ C r ∫₀¹ ⨍_{B(rs)} |Df(z) - Df(x)| dz ds
  + C r ∫₀¹ |[Df]_s|(B(rs)) / (rs)ⁿ ds`.

`BVDecomp.enorm_integral_test_le` is this inequality, with the right side bounded by
`r ℒⁿ(B(r)) · 2δ` when the two densities are at most `δ` at all scales up to `r`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ} {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

theorem aestronglyMeasurable_ray_integral {u : E d → ℝ} (hu : ContDiff ℝ 1 u) {φ : E d → ℝ}
    (hφ : Continuous φ) (ℓ x : E d) :
    AEStronglyMeasurable (fun s : ℝ => ∫ y, φ y * (fderiv ℝ u (x + s • (y - x)) (y - x) -
      inner ℝ ℓ (y - x))) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hc : Continuous (fun p : ℝ × E d => φ p.2 * (fderiv ℝ u (x + p.1 • (p.2 - x)) (p.2 - x) -
      inner ℝ ℓ (p.2 - x))) := by
    have := hu.continuous_fderiv one_ne_zero
    fun_prop
  exact hc.aestronglyMeasurable.integral_prod_right' (ν := (volume : Measure (E d)))
    (μ := volume.restrict (Ioc (0 : ℝ) 1))

/-- The integral of a test function against the affine remainder splits. -/
theorem integral_mul_sub_split {u : E d → ℝ} {φ : E d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hu : Integrable (fun y => φ y * u y) volume) (ℓ x : E d)
    (c : ℝ) :
    ∫ y, φ y * (u y - c - inner ℝ ℓ (y - x)) =
      (∫ y, φ y * u y) - c * (∫ y, φ y) - ∫ y, φ y * inner ℝ ℓ (y - x) := by
  have h1 : Integrable φ volume := hφ.integrable_of_hasCompactSupport hφc
  have h2 : Integrable (fun y => φ y * inner ℝ ℓ (y - x)) volume :=
    (hφ.mul
        (continuous_const.inner
        (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      (hφc.mul_right)
  have e : ∀ y, φ y * (u y - c - inner ℝ ℓ (y - x)) =
      φ y * u y - c * φ y - φ y * inner ℝ ℓ (y - x) := fun y => by ring
  simp_rw [e]
  have h3 : Integrable (fun y => φ y * u y - c * φ y) volume := hu.sub (h1.const_mul c)
  rw [integral_sub h3 h2, integral_sub hu (h1.const_mul c), integral_const_mul]

/-- **Steps 3 and 4 against a test function** (Evans–Gariepy, pp. 258–260). -/
theorem BVDecomp.enorm_integral_test_le (h : BVDecomp f μ σ g N) {x : E d}
    (hfx : Tendsto (fun n : ℕ => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) x)
      atTop (𝓝 (f x)))
    {A : ℝ≥0∞} (hAtop : A ≠ ⊤) {ρ₀ ρ₁ : ℝ} {δ : ℝ≥0∞}
    (hA : ∀ t : ℝ, 0 < t → t ≤ ρ₀ → μ (closedBall x t) ≤ A * ballVol d t)
    (hδ1 : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∫⁻ z in closedBall x ρ, ‖g z - g x‖ₑ ≤ δ * ballVol d ρ)
    (hδ2 : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → μ (closedBall x ρ ∩ N) ≤ δ * ballVol d ρ)
    {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφ1 : ∀ y, |φ y| ≤ 1)
    {r : ℝ} (hr : 0 < r) (hrρ₁ : r ≤ ρ₁) (hrρ₀ : 2 * r ≤ ρ₀) (htφ : tsupport φ ⊆ ball x r) :
    ‖∫ y, φ y * (f y - f x - inner ℝ (g x) (y - x))‖ₑ ≤
      ENNReal.ofReal r * (2 * δ * ballVol d r) := by
  set ℓ := g x with hℓ
  set Mbd : ℝ≥0∞ := ENNReal.ofReal r * (4 ^ d * A * ballVol d r) +
    ‖ℓ‖ₑ * ENNReal.ofReal r * ballVol d r with hMbd
  have hMtop : Mbd ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hAtop) (measure_closedBall_lt_top.ne)),
      ENNReal.mul_ne_top (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top)
        (measure_closedBall_lt_top.ne)⟩
  set J0 : ℝ → ℝ := fun s => (s ^ d)⁻¹ * (s⁻¹ * ((∫ z, inner ℝ (rayField φ x s z) (g z - ℓ)) +
        ∫ z in N, inner ℝ (rayField φ x s z) (σ z) ∂μ)) with hJ0
  set Jn : ℕ → ℝ → ℝ := fun n s => ∫ y, φ y * (fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
    volume] molSeq d n) (x + s • (y - x)) (y - x) - inner ℝ ℓ (y - x)) with hJn
  -- the integrals against `φ` converge
  have hlim1 : Tendsto (fun n : ℕ => ∫ y, φ y * ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      molSeq d n) y - (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) x -
        inner ℝ ℓ (y - x))) atTop (𝓝 (∫ y, φ y * (f y - f x - inner ℝ ℓ (y - x)))) := by
    have hφcont := hφ.continuous
    have hint : ∀ n : ℕ, Integrable (fun y => φ y * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        molSeq d n) y) volume := fun n =>
      (hφcont.mul (h.contDiff_convolution_molSeq n).continuous).integrable_of_hasCompactSupport
        hφc.mul_right
    have hintf : Integrable (fun y => φ y * f y) volume := by
      simpa [smul_eq_mul] using h.hfloc.integrable_smul_left_of_hasCompactSupport hφcont hφc
    simp_rw [integral_mul_sub_split hφcont hφc (hint _) ℓ x, ]
    rw [integral_mul_sub_split hφcont hφc hintf ℓ x]
    refine Tendsto.sub (Tendsto.sub ?_ (hfx.mul_const _)) tendsto_const_nhds
    simpa [mul_comm] using tendsto_integral_mul_convolution h.hfloc hφcont hφc
  -- the dominated convergence in `s`
  have hlim2 : Tendsto (fun n : ℕ => ∫ s in Ioc (0 : ℝ) 1, Jn n s) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) 1, J0 s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mbd.toReal) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun n =>
        aestronglyMeasurable_ray_integral (h.contDiff_convolution_molSeq n) hφ.continuous ℓ x
    · have hε : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ r :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hr))
      filter_upwards [hε] with n hn
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      have := h.enorm_ray_integral_le hφ1 hr htφ hs.1 hs.2 ℓ hA hrρ₀ n hn
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono hMtop this
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      exact h.tendsto_ray_integral hφ htφ hs.1 ℓ
  have hI : ∫ y, φ y * (f y - f x - inner ℝ ℓ (y - x)) = ∫ s in Ioc (0 : ℝ) 1, J0 s := by
    have : ∀ n : ℕ, ∫ y, φ y * ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) y -
        (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) x - inner ℝ ℓ (y - x)) =
        ∫ s in Ioc (0 : ℝ) 1, Jn n s := fun n =>
      integral_mul_sub_eq_integral_ray (h.contDiff_convolution_molSeq n) hφ.continuous hφc ℓ x
    simp_rw [this] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  rw [hI]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖J0 s‖ₑ
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal r * (2 * δ * ballVol d r) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        exact h.enorm_limit_le hφ1 hr htφ hs.1 ℓ
          (hδ1 (r * s) (by nlinarith [hs.1]) (by nlinarith [hs.1, hs.2]))
          (hδ2 (r * s) (by nlinarith [hs.1]) (by nlinarith [hs.1, hs.2]))
    _ = ENNReal.ofReal r * (2 * δ * ballVol d r) := by simp

theorem volume_ball_eq_closedBall (x : E d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = volume (closedBall x r) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, volume_closedBall_eq x hr.le,
    finrank_euclideanSpace_fin]

/-- **The `L¹` estimate at a good point** (Evans–Gariepy, p. 260, `(⋆⋆)`): for every `δ > 0`,
for all small `r`, `∫_{B(x,r)} |f - f(x) - g(x)·(· - x)| ≤ 2 δ r ℒⁿ(B(x,r))`. -/
theorem BVDecomp.eventually_lintegral_le (h : BVDecomp f μ σ g N) {x : E d}
    (hx : IsBVGoodPoint f g μ N x)
    (hfx : Tendsto (fun n : ℕ => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) x)
      atTop (𝓝 (f x))) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∫⁻ y in ball x r, ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ≤
      ENNReal.ofReal r * (2 * δ * volume (ball x r)) := by
  have hm := h.mass_le_of_good hx
  have h1 := ENNReal.tendsto_nhds_zero.1 hx.gb δ hδ
  have h2 := ENNReal.tendsto_nhds_zero.1 hx.sc δ hδ
  obtain ⟨a, ha, hasub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hm.and (h1.and h2) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, _)
  filter_upwards [Ioo_mem_nhdsGT (half_pos ha)] with r hr
  have hr0 : 0 < r := hr.1
  have hra : 2 * r < a := by linarith [hr.2]
  have hconv : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 * r →
      (μ (closedBall x ρ) ≤ (‖g x‖ₑ + 2) * ballVol d ρ) ∧
      ∫⁻ y in closedBall x ρ, ‖g y - g x‖ₑ ≤ δ * ballVol d ρ ∧
      μ (closedBall x ρ ∩ N) ≤ δ * ballVol d ρ := by
    intro ρ hρ hρr
    obtain ⟨c1, c2, c3⟩ := hasub ⟨hρ, lt_of_le_of_lt hρr hra⟩
    have hv : volume (closedBall x ρ) = ballVol d ρ := Measure.addHaar_closedBall_center _ _ _
    have hne0 := (volume_closedBall_pos' x hρ).ne'
    have hnet := volume_closedBall_ne_top x ρ
    rw [ENNReal.div_le_iff hne0 hnet] at c2 c3
    rw [hv] at c1 c2 c3
    exact ⟨c1, c2, c3⟩
  have hc := isCompact_closedBall x r
  have hI : IntegrableOn (fun y => f y - f x - inner ℝ (g x) (y - x)) (ball x r) volume := by
    have h1 : IntegrableOn f (closedBall x r) volume := h.hfloc.integrableOn_isCompact hc
    have h2 : IntegrableOn (fun y => f x + inner ℝ (g x) (y - x)) (closedBall x r) volume :=
      (by fun_prop : Continuous fun y : E d =>
        f x + inner ℝ (g x) (y - x)).continuousOn.integrableOn_compact hc
    exact ((h1.sub h2).mono_set ball_subset_closedBall).congr_fun
      (fun y _ => by simp only [Pi.sub_apply]; ring) measurableSet_ball
  have hv : volume (ball x r) = ballVol d r := by
    rw [volume_ball_eq_closedBall x hr0]; exact Measure.addHaar_closedBall_center _ _ _
  rw [hv]
  refine lintegral_enorm_le_of_test hI fun φ hφ hφc hφ1 htφ => ?_
  refine h.enorm_integral_test_le hfx (A := ‖g x‖ₑ + 2) (by simp) (ρ₀ := 2 * r) (ρ₁ := r) (δ := δ)
    (fun t ht htr => ?_) (fun ρ hρ hρr => (hconv ρ hρ (by linarith)).2.1)
    (fun ρ hρ hρr => (hconv ρ hρ (by linarith)).2.2) hφ hφc hφ1 hr0 le_rfl le_rfl htφ
  exact (hconv t ht htr).1

/-- **Step 4 of Theorem 6.1** (Evans–Gariepy, p. 260, `(⋆⋆)`): for almost every `x`,
`⨍_{B(x,r)} |f - f(x) - g(x)·(· - x)| = o(r)`. -/
theorem BVDecomp.ae_l1_differentiable (h : BVDecomp f μ σ g N) :
    ∀ᵐ x : E d, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      ⨍⁻ y in ball x r, ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ∂volume) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [h.ae_isBVGoodPoint, ae_tendsto_convolution h.hfloc] with x hx hfx
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hδ : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have h2δ : 2 * (ε / 2) ≤ ε := by
    rw [mul_comm]; exact (ENNReal.div_mul_cancel (by norm_num) (by norm_num)).le
  filter_upwards [h.eventually_lintegral_le hx hfx hδ, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  have hV0 : volume (ball x r) ≠ 0 := (measure_ball_pos _ _ hr0').ne'
  have hVt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  rw [setLAverage_eq]
  calc ENNReal.ofReal r⁻¹ * ((∫⁻ y in ball x r, ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ) /
        volume (ball x r))
      ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r * (2 * (ε / 2) * volume (ball x r)) /
        volume (ball x r)) := by gcongr
    _ = 2 * (ε / 2) := by
        rw [show ENNReal.ofReal r * (2 * (ε / 2) * volume (ball x r)) =
          (ENNReal.ofReal r * (2 * (ε / 2))) * volume (ball x r) by ring,
          ENNReal.mul_div_cancel_right hV0 hVt, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr0'.ne']
        simp
    _ ≤ ε := h2δ

end AnalysisBase.BoundedVariation
