/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.SemiconcaveSupergradients
import AnalysisBase.Convex.SupergradientOperations

/-!
# Bounded Supergradients Imply Global Lipschitz Continuity

This file formalizes Lemma 1.33 (`super gradient bound implies globally Lipschitz`) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`,
lines 1638–1641; left as Exercise 1.34 at line 1657, with no solution in
`appendix-HJ-problems.tex`).

## Statement and proof overview

If `u : EuclideanSpace ℝ (Fin n) → ℝ` is continuous (no boundedness assumed) and every Fréchet
supergradient `p` of `u` at every `x` satisfies `‖p‖ ≤ C₁` (`C₁ : ℝ≥0`), then `u` is globally
Lipschitz with constant `C₁` (`LipschitzWith C₁ u`).

Because the book leaves this lemma as an exercise, we prove it directly from `IsSupergradient`
by a smooth radial barrier argument: supposing `u x₀ - u y₀ > (C₁ + ε) * ‖x₀ - y₀‖`, we maximize
`u(z) - u(y₀) - (C₁ + ε) * √(‖z - y₀‖² + δ²) - η / (R² - ‖z - y₀‖²)` over `ball y₀ R`
(`R = ‖x₀ - y₀‖ + 1`). For small `δ, η > 0`, the maximum is attained at an interior point
`z* ∈ ball y₀ R` bounded away from `y₀` by continuity of `u` at `y₀`, yielding a supergradient
of `u` at `z*` with norm strictly exceeding `C₁`, a contradiction.

## Main results

* `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le`:
  Lemma 1.33 (`chapter1-HJ.tex`, lines 1638–1641).
-/

set_option autoImplicit false

open Filter Topology Metric Set
open scoped NNReal RealInnerProductSpace

namespace AnalysisBase.Convex

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The gradient of the radial barrier `A √(‖w - y₀‖² + δ²) + η / (R² - ‖w - y₀‖²)` inside the ball
of radius `R` about `y₀`. -/
lemma hasGradientAt_radial_barrier {n : ℕ} (y₀ z : E n)
    {A δ η R : ℝ} (hδ : 0 < δ) (hz : ‖z - y₀‖ < R) :
    HasGradientAt
      (fun w : E n => A * Real.sqrt (‖w - y₀‖ ^ 2 + δ ^ 2) + η / (R ^ 2 - ‖w - y₀‖ ^ 2))
      ((A / Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2) + 2 * η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • (z - y₀))
      z := by
  have hs_pos : 0 < ‖z - y₀‖ ^ 2 + δ ^ 2 := by positivity
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg _) hz
  have hden_pos : 0 < R ^ 2 - ‖z - y₀‖ ^ 2 := by nlinarith only [hz, norm_nonneg (z - y₀)]
  have hsq := hasFDerivAt_norm_sub_sq y₀ z
  -- First term: A * √(‖w - y₀‖² + δ²)
  have h1d : HasDerivAt (fun s : ℝ => A * Real.sqrt (s + δ ^ 2))
      (A * (2 * Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2))⁻¹) (‖z - y₀‖ ^ 2) := by
    have ha : HasDerivAt (fun s : ℝ => s + δ ^ 2) 1 (‖z - y₀‖ ^ 2) :=
      (hasDerivAt_id _).add_const _
    have hs := (Real.hasDerivAt_sqrt hs_pos.ne').comp (‖z - y₀‖ ^ 2) ha
    simpa [mul_one] using hs.const_mul A
  have h1 : HasFDerivAt (fun w : E n => A * Real.sqrt (‖w - y₀‖ ^ 2 + δ ^ 2))
      ((A / Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (z - y₀)) z := by
    have hc := h1d.comp_hasFDerivAt z hsq
    change HasFDerivAt (fun w : E n => A * Real.sqrt (‖w - y₀‖ ^ 2 + δ ^ 2))
      ((A * (2 * Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2))⁻¹) • ((2 : ℝ) • innerSL ℝ (z - y₀))) z at hc
    have heq : (A * (2 * Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2))⁻¹) • ((2 : ℝ) • innerSL ℝ (z - y₀)) =
        (A / Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (z - y₀) := by
      ext v
      simp only [smul_apply, smul_eq_mul]
      have hne : Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hne]
    rwa [heq] at hc
  -- Second term: η / (R² - ‖w - y₀‖²)
  have h2d : HasDerivAt (fun s : ℝ => η / (R ^ 2 - s))
      (η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) (‖z - y₀‖ ^ 2) := by
    have hb : HasDerivAt (fun s : ℝ => R ^ 2 - s) (-1) (‖z - y₀‖ ^ 2) := by
      have hsub : HasDerivAt (fun s : ℝ => R ^ 2 - s) (0 - 1) (‖z - y₀‖ ^ 2) :=
        (hasDerivAt_const (‖z - y₀‖ ^ 2) (R ^ 2)).sub (hasDerivAt_id (‖z - y₀‖ ^ 2))
      simpa only [zero_sub] using hsub
    have hinv := (hasDerivAt_inv hden_pos.ne').comp (‖z - y₀‖ ^ 2) hb
    have hmul : HasDerivAt (fun s : ℝ => η * (R ^ 2 - s)⁻¹)
        (η * (-((R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2)⁻¹ * -1)) (‖z - y₀‖ ^ 2) :=
      hinv.const_mul η
    have hfun : (fun s : ℝ => η / (R ^ 2 - s)) = fun s => η * (R ^ 2 - s)⁻¹ :=
      funext fun s => div_eq_mul_inv _ _
    have hval : η * (-((R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2)⁻¹ * -1) =
        η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2 := by
      field_simp [hden_pos.ne']
    rw [hfun, ← hval]
    exact hmul
  have h2 : HasFDerivAt (fun w : E n => η / (R ^ 2 - ‖w - y₀‖ ^ 2))
      ((2 * η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • innerSL ℝ (z - y₀)) z := by
    have hc := h2d.comp_hasFDerivAt z hsq
    change HasFDerivAt (fun w : E n => η / (R ^ 2 - ‖w - y₀‖ ^ 2))
      ((η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • ((2 : ℝ) • innerSL ℝ (z - y₀))) z at hc
    have heq : (η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • ((2 : ℝ) • innerSL ℝ (z - y₀)) =
        (2 * η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • innerSL ℝ (z - y₀) := by
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring
    rwa [heq] at hc
  rw [HasGradientAt, HasGradientAtFilter]
  have hsum : HasFDerivAt
      (fun w : E n => A * Real.sqrt (‖w - y₀‖ ^ 2 + δ ^ 2) + η / (R ^ 2 - ‖w - y₀‖ ^ 2))
      ((A / Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (z - y₀) +
        (2 * η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • innerSL ℝ (z - y₀)) z :=
    h1.add h2
  have heq : (A / Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (z - y₀) +
      (2 * η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • innerSL ℝ (z - y₀) =
      InnerProductSpace.toDual ℝ (E n)
        ((A / Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2) +
          2 * η / (R ^ 2 - ‖z - y₀‖ ^ 2) ^ 2) • (z - y₀)) := by
    ext v
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul]
    ring
  rwa [heq] at hsum

/-- **Lemma 1.33** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1638–1641; Exercise 1.34, line 1657):

Let `u : EuclideanSpace ℝ (Fin n) → ℝ` be continuous (not necessarily bounded) and `C₁ : ℝ≥0`.
If every Fréchet supergradient `p` of `u` at every `x` satisfies `‖p‖ ≤ C₁`, then `u` is globally
Lipschitz with constant `C₁` (`LipschitzWith C₁ u`). -/
theorem lipschitzWith_of_forall_isSupergradient_norm_le {n : ℕ} {C₁ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    (hbound : ∀ x p, IsSupergradient u x p → ‖p‖ ≤ (C₁ : ℝ)) :
    LipschitzWith C₁ u := by
  -- It suffices to show u x₀ - u y₀ ≤ C₁ * ‖x₀ - y₀‖ for all x₀, y₀
  have hstep : ∀ x₀ y₀ : E n, u x₀ - u y₀ ≤ (C₁ : ℝ) * ‖x₀ - y₀‖ := by
    intro x₀ y₀
    by_cases hxy : x₀ = y₀
    · subst hxy; simp
    have hnorm_pos : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    by_contra hnot
    push Not at hnot
    -- Choose ε > 0 so that u x₀ - u y₀ > (C₁ + ε) * ‖x₀ - y₀‖
    let gap : ℝ := u x₀ - u y₀ - (C₁ : ℝ) * ‖x₀ - y₀‖
    have hgap_pos : 0 < gap := sub_pos.mpr hnot
    let ε : ℝ := gap / (2 * ‖x₀ - y₀‖)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    let A : ℝ := (C₁ : ℝ) + ε
    have hA_gt : (C₁ : ℝ) < A := by dsimp only [A]; linarith
    have hA_pos : 0 < A := lt_of_le_of_lt C₁.coe_nonneg hA_gt
    have hdiff_gt : A * ‖x₀ - y₀‖ < u x₀ - u y₀ := by
      have h1 : ε * ‖x₀ - y₀‖ = gap / 2 := by
        dsimp only [ε]; field_simp [hnorm_pos.ne']
      dsimp only [A, gap] at h1 ⊢
      linarith
    let γ : ℝ := (u x₀ - u y₀ - A * ‖x₀ - y₀‖) / 2
    have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
    -- Continuity of u at y₀ gives ρ > 0 such that u z - u y₀ < γ on ball y₀ ρ
    have hcont_y₀ := Metric.continuousAt_iff.mp (hu.continuousAt (x := y₀)) γ hγ_pos
    obtain ⟨ρ, hρ_pos, hρ⟩ := hcont_y₀
    -- Radius R = ‖x₀ - y₀‖ + 1 > ‖x₀ - y₀‖
    let R : ℝ := ‖x₀ - y₀‖ + 1
    have hR_gt : ‖x₀ - y₀‖ < R := by dsimp only [R]; linarith
    have hR_pos : 0 < R := lt_trans hnorm_pos hR_gt
    have hR2_pos : 0 < R ^ 2 - ‖x₀ - y₀‖ ^ 2 := by nlinarith [norm_nonneg (x₀ - y₀)]
    -- Choose δ > 0 small enough for both A * δ < γ / 2 and A * ρ / √(ρ² + δ²) > C₁
    have hratio : ∃ δ : ℝ, 0 < δ ∧ A * δ < γ / 2 ∧
        (C₁ : ℝ) < A * ρ / Real.sqrt (ρ ^ 2 + δ ^ 2) := by
      have htend : Tendsto (fun t : ℝ => A * ρ / Real.sqrt (ρ ^ 2 + t ^ 2)) (𝓝[>] 0)
          (𝓝 (A * ρ / Real.sqrt (ρ ^ 2 + 0 ^ 2))) := by
        have h1 : Tendsto (fun t : ℝ => ρ ^ 2 + t ^ 2) (𝓝 0) (𝓝 (ρ ^ 2 + 0 ^ 2)) :=
          tendsto_const_nhds.add (tendsto_id.pow 2)
        have h2 : Tendsto (fun t : ℝ => Real.sqrt (ρ ^ 2 + t ^ 2)) (𝓝 0)
            (𝓝 (Real.sqrt (ρ ^ 2 + 0 ^ 2))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp h1
        have h3 : Real.sqrt (ρ ^ 2 + 0 ^ 2) ≠ 0 := by
          simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hρ_pos.le]
          exact hρ_pos.ne'
        exact (tendsto_const_nhds.div h2 h3).mono_left nhdsWithin_le_nhds
      have hlim_eq : A * ρ / Real.sqrt (ρ ^ 2 + 0 ^ 2) = A := by
        simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hρ_pos.le]
        field_simp [hρ_pos.ne']
      rw [hlim_eq] at htend
      have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (C₁ : ℝ) < A * ρ / Real.sqrt (ρ ^ 2 + t ^ 2) :=
        htend.eventually (Ioi_mem_nhds hA_gt)
      have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < γ / (2 * A) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < γ / (2 * A)))
      obtain ⟨δ, ⟨hδ_c1, hδ_lt⟩, hδ_pos⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
      refine ⟨δ, hδ_pos, ?_, hδ_c1⟩
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mp hδ_lt
      linarith
    obtain ⟨δ, hδ_pos, hAδ_lt, hδ_grad⟩ := hratio
    -- Choose η > 0 so that η / (R² - ‖x₀ - y₀‖²) < γ / 2
    let η : ℝ := γ * (R ^ 2 - ‖x₀ - y₀‖ ^ 2) / 4
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_x₀ : η / (R ^ 2 - ‖x₀ - y₀‖ ^ 2) < γ / 2 := by
      have : η / (R ^ 2 - ‖x₀ - y₀‖ ^ 2) = γ / 4 := by
        dsimp only [η]; field_simp [hR2_pos.ne']
      linarith
    -- Define the radial barrier φ and objective F = u - u y₀ - φ
    let φ : E n → ℝ := fun z =>
      A * Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2) + η / (R ^ 2 - ‖z - y₀‖ ^ 2)
    let F : E n → ℝ := fun z => u z - u y₀ - φ z
    -- Bound F x₀ > γ
    have hFx₀ : γ < F x₀ := by
      have hsqrt_le : Real.sqrt (‖x₀ - y₀‖ ^ 2 + δ ^ 2) ≤ ‖x₀ - y₀‖ + δ := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [norm_nonneg (x₀ - y₀)]
      have hA_le : A * Real.sqrt (‖x₀ - y₀‖ ^ 2 + δ ^ 2) ≤ A * ‖x₀ - y₀‖ + A * δ := by
        nlinarith [hA_pos]
      dsimp only [F, φ, γ] at hAδ_lt hη_x₀ ⊢
      linarith
    -- Bound u z - u y₀ from above on compact closedBall y₀ R
    obtain ⟨zM, _, hzM_max⟩ := (isCompact_closedBall y₀ R).exists_isMaxOn
      ⟨y₀, Metric.mem_closedBall_self hR_pos.le⟩ (hu.sub continuous_const).continuousOn
    let M : ℝ := max (u zM - u y₀) 0
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    have hM_bound : ∀ z ∈ closedBall y₀ R, u z - u y₀ ≤ M := fun z hz =>
      (hzM_max hz).trans (le_max_left _ _)
    -- Choose inner radius r₀ ∈ (‖x₀ - y₀‖, R) so that F z < 0 on ball y₀ R \ closedBall y₀ r₀
    let s : ℝ := min ((R ^ 2 - ‖x₀ - y₀‖ ^ 2) / 2) (η / (M + 1))
    have hs_pos : 0 < s := lt_min (half_pos hR2_pos) (by positivity)
    have hs_lt_R2 : s < R ^ 2 := by
      have h1 : s ≤ (R ^ 2 - ‖x₀ - y₀‖ ^ 2) / 2 := min_le_left _ _
      nlinarith [norm_nonneg (x₀ - y₀)]
    let r₀ : ℝ := Real.sqrt (R ^ 2 - s)
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
    have hr₀_sq : r₀ ^ 2 = R ^ 2 - s := Real.sq_sqrt (by linarith)
    have hr₀_lt_R : r₀ < R := by
      rw [Real.sqrt_lt' hR_pos]
      linarith
    have hx₀_le_r₀ : ‖x₀ - y₀‖ ≤ r₀ := by
      have h1 : s ≤ (R ^ 2 - ‖x₀ - y₀‖ ^ 2) / 2 := min_le_left _ _
      have h2 : ‖x₀ - y₀‖ ^ 2 ≤ R ^ 2 - s := by linarith
      rw [← Real.sqrt_sq (norm_nonneg (x₀ - y₀))]
      exact Real.sqrt_le_sqrt h2
    -- Continuity of F on closedBall y₀ r₀
    have hF_contOn : ContinuousOn F (closedBall y₀ r₀) := by
      have hφ_contOn : ContinuousOn φ (closedBall y₀ r₀) := by
        refine (continuousOn_const.mul
          (Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).norm.pow 2 |>.add
            continuous_const)).continuousOn).add ?_
        refine continuousOn_const.div
          (continuousOn_const.sub ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
          fun z hz => ?_
        have hle : ‖z - y₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hlt : ‖z - y₀‖ < R := lt_of_le_of_lt hle hr₀_lt_R
        have : 0 < R ^ 2 - ‖z - y₀‖ ^ 2 := by nlinarith [norm_nonneg (z - y₀)]
        exact this.ne'
      exact (hu.sub continuous_const).continuousOn.sub hφ_contOn
    -- Maximize F on closedBall y₀ r₀
    obtain ⟨zm, hzm_mem, hzm_max⟩ := (isCompact_closedBall y₀ r₀).exists_isMaxOn
      ⟨x₀, by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀_le_r₀⟩ hF_contOn
    have hzm_ball : zm ∈ ball y₀ R := by
      have hle : dist zm y₀ ≤ r₀ := Metric.mem_closedBall.mp hzm_mem
      exact Metric.mem_ball.mpr (lt_of_le_of_lt hle hr₀_lt_R)
    have hFzm : γ < F zm := lt_of_lt_of_le hFx₀
      (hzm_max (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀_le_r₀))
    -- Show zm is a global maximum of F on ball y₀ R (hence a local max of u - φ)
    have hzm_glob : ∀ z ∈ ball y₀ R, F z ≤ F zm := fun z hz => by
      by_cases hzr : z ∈ closedBall y₀ r₀
      · exact hzm_max hzr
      · have hgt : r₀ < ‖z - y₀‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hzr
        have hz_lt_R : ‖z - y₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hden_pos : 0 < R ^ 2 - ‖z - y₀‖ ^ 2 := by nlinarith [norm_nonneg (z - y₀)]
        have hden_lt : R ^ 2 - ‖z - y₀‖ ^ 2 < s := by
          have : r₀ ^ 2 < ‖z - y₀‖ ^ 2 := by nlinarith [hr₀_pos]
          linarith
        have hbar_gt : M + 1 < η / (R ^ 2 - ‖z - y₀‖ ^ 2) := by
          have hs_le : s ≤ η / (M + 1) := min_le_right _ _
          have h1 : R ^ 2 - ‖z - y₀‖ ^ 2 < η / (M + 1) := lt_of_lt_of_le hden_lt hs_le
          rw [lt_div_iff₀ hden_pos]
          have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp h1
          linarith only [h2]
        have hu_le : u z - u y₀ ≤ M := hM_bound z (Metric.ball_subset_closedBall hz)
        have hA_nonneg : 0 ≤ A * Real.sqrt (‖z - y₀‖ ^ 2 + δ ^ 2) := by positivity
        have hFz_neg : F z < 0 := by dsimp only [F, φ]; linarith only [hu_le, hA_nonneg, hbar_gt]
        linarith only [hFz_neg, hFzm, hγ_pos]
    have hloc : IsLocalMax (fun z => u z - φ z) zm := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzm_ball) fun z hz => ?_
      have := hzm_glob z hz
      dsimp only [F] at this
      linarith only [this]
    -- Deduce ‖zm - y₀‖ ≥ ρ from F zm > γ
    have hzm_ge_ρ : ρ ≤ ‖zm - y₀‖ := by
      by_contra hlt_ρ
      push Not at hlt_ρ
      have hdist : dist zm y₀ < ρ := by rwa [dist_eq_norm]
      have hu_lt : u zm - u y₀ < γ := by
        have := hρ hdist
        rw [Real.dist_eq] at this
        exact (abs_lt.mp this).2
      have hφ_nonneg : 0 ≤ φ zm := by
        have hden_pos : 0 < R ^ 2 - ‖zm - y₀‖ ^ 2 := by
          have h1 : ‖zm - y₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hzm_ball
          nlinarith only [h1, norm_nonneg (zm - y₀)]
        dsimp only [φ]
        positivity
      dsimp only [F] at hFzm
      linarith only [hu_lt, hφ_nonneg, hFzm]
    -- Compute gradient p = ∇φ(zm), obtain IsSupergradient u zm p, and derive ‖p‖ > C₁
    let c : ℝ := A / Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2) +
      2 * η / (R ^ 2 - ‖zm - y₀‖ ^ 2) ^ 2
    have hzm_lt_R : ‖zm - y₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hzm_ball
    have hgrad : HasGradientAt φ (c • (zm - y₀)) zm :=
      hasGradientAt_radial_barrier y₀ zm hδ_pos hzm_lt_R
    have hsup : IsSupergradient u zm (c • (zm - y₀)) :=
      isSupergradient_of_isLocalMax_sub hloc hgrad
    have hnorm_le : ‖c • (zm - y₀)‖ ≤ (C₁ : ℝ) := hbound zm (c • (zm - y₀)) hsup
    have hc_pos : 0 < c := by
      have hden_pos : 0 < R ^ 2 - ‖zm - y₀‖ ^ 2 := by
        nlinarith only [hzm_lt_R, norm_nonneg (zm - y₀)]
      have hsq_pos : 0 < ‖zm - y₀‖ ^ 2 + δ ^ 2 := by positivity
      dsimp only [c]
      positivity
    have hnorm_gt : (C₁ : ℝ) < ‖c • (zm - y₀)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hden_pos : 0 < R ^ 2 - ‖zm - y₀‖ ^ 2 := by
        nlinarith only [hzm_lt_R, norm_nonneg (zm - y₀)]
      have hterm2_nonneg : 0 ≤ 2 * η / (R ^ 2 - ‖zm - y₀‖ ^ 2) ^ 2 := by positivity
      have hc_ge : A / Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2) ≤ c := by
        dsimp only [c]; linarith only [hterm2_nonneg]
      have hratio_mono : ρ / Real.sqrt (ρ ^ 2 + δ ^ 2) ≤
          ‖zm - y₀‖ / Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2) := by
        have hsq1 : 0 < Real.sqrt (ρ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hsq2 : 0 < Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [div_le_div_iff₀ hsq1 hsq2]
        have hsq_le : (ρ * Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2)) ^ 2 ≤
            (‖zm - y₀‖ * Real.sqrt (ρ ^ 2 + δ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hρ2 : ρ ^ 2 ≤ ‖zm - y₀‖ ^ 2 := by nlinarith only [hρ_pos, hzm_ge_ρ]
          nlinarith only [hρ2, sq_nonneg δ]
        have hnonneg1 : 0 ≤ ρ * Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2) :=
          mul_nonneg hρ_pos.le hsq2.le
        have hnonneg2 : 0 ≤ ‖zm - y₀‖ * Real.sqrt (ρ ^ 2 + δ ^ 2) :=
          mul_nonneg (norm_nonneg (zm - y₀)) hsq1.le
        nlinarith only [hsq_le, hnonneg1, hnonneg2]
      have hmul : A * ρ / Real.sqrt (ρ ^ 2 + δ ^ 2) ≤
          A / Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2) * ‖zm - y₀‖ := by
        have := mul_le_mul_of_nonneg_left hratio_mono hA_pos.le
        simpa [mul_div_assoc, div_mul_eq_mul_div] using this
      have hmul2 : A / Real.sqrt (‖zm - y₀‖ ^ 2 + δ ^ 2) * ‖zm - y₀‖ ≤ c * ‖zm - y₀‖ :=
        mul_le_mul_of_nonneg_right hc_ge (norm_nonneg _)
      linarith only [hδ_grad, hmul, hmul2]
    linarith only [hnorm_le, hnorm_gt]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  refine ⟨?_, hstep x y⟩
  have := hstep y x
  rw [norm_sub_rev] at this
  linarith

end AnalysisBase.Convex
