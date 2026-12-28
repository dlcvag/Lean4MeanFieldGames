/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.SignedDistance

/-!
# The ball is a convex `C²` domain

A non-vacuity check for the definition `IsC2Domain` (open, bounded, with the oriented distance
`C²` on a neighbourhood of the boundary), as used in the draft of Gomes–Ricciardi.

For `c : E` and `0 < R` in a nontrivial real inner product space:

* `infDist_sphere`: `infDist x (sphere c R) = |R - dist x c|`.
* `signedDist_ball`: `signedDist (ball c R) x = R - dist x c` for every `x`.
* `isC2Domain_ball`, `ball_isConvexC2Domain`: the ball is nonempty, convex and a `C²` domain.
* `neg_gradient_signedDist_ball`: on the sphere, `-∇ signedDist = (1 / R) • (x - c)`, of norm `1`.
* `not_isC2Domain_ball_diff_singleton`: the punctured ball is *not* a `C²` domain.
-/

namespace AnalysisBase.Domains

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set `Ω` is a `C²` domain if it is open, bounded, and its oriented distance to the boundary
is `C²` on an open neighbourhood of the boundary. -/
def IsC2Domain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∃ U : Set E, IsOpen U ∧ frontier Ω ⊆ U ∧ ContDiffOn ℝ 2 (signedDist Ω) U

section Distance

variable [Nontrivial E]

/-- Every vector is a multiple of a unit vector by its norm. -/
theorem exists_unit_smul (v : E) : ∃ u : E, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  by_cases hv : v = 0
  · obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one' ℝ)
    exact ⟨u, hu, by simp [hv]⟩
  · refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- The distance from a point to a sphere. -/
theorem infDist_sphere (c x : E) {R : ℝ} (hR : 0 ≤ R) :
    infDist x (sphere c R) = |R - dist x c| := by
  obtain ⟨u, hu, hxu⟩ := exists_unit_smul (x - c)
  have hne : (sphere c R).Nonempty := ⟨c + R • u, by
    simp [norm_smul, hu, abs_of_nonneg hR]⟩
  refine le_antisymm ?_ ?_
  · refine (infDist_le_dist_of_mem (y := c + R • u) (by
      simp [norm_smul, hu, abs_of_nonneg hR])).trans (le_of_eq ?_)
    have : x - (c + R • u) = (‖x - c‖ - R) • u := by
      rw [sub_smul, ← hxu]; abel
    rw [dist_eq_norm, this, norm_smul, hu, mul_one, Real.norm_eq_abs, ← dist_eq_norm,
      abs_sub_comm]
  · rw [le_infDist hne]
    intro y hy
    rw [mem_sphere] at hy
    calc |R - dist x c| = |dist y c - dist x c| := by rw [hy]
      _ ≤ dist y x := abs_dist_sub_le y x c
      _ = dist x y := dist_comm _ _

/-- **Signed distance to a ball.** -/
theorem signedDist_ball (c : E) {R : ℝ} (hR : 0 < R) (x : E) :
    signedDist (ball c R) x = R - dist x c := by
  by_cases hx : x ∈ ball c R
  · rw [signedDist_of_mem_frontier_form hx, frontier_ball c hR.ne', infDist_sphere c x hR.le,
      abs_of_nonneg (by rw [mem_ball] at hx; linarith)]
  · rw [signedDist_of_notMem_frontier_form hx, frontier_ball c hR.ne', infDist_sphere c x hR.le,
      abs_of_nonpos (by rw [mem_ball, not_lt] at hx; linarith)]
    ring

theorem signedDist_ball_eq (c : E) {R : ℝ} (hR : 0 < R) :
    signedDist (ball c R) = fun x => R - ‖x - c‖ := by
  funext x
  rw [signedDist_ball c hR, dist_eq_norm]

/-- The derivative of the signed distance to a ball away from its centre. -/
theorem hasFDerivAt_signedDist_ball (c : E) {R : ℝ} (hR : 0 < R) {x : E} (hx : x ≠ c) :
    HasFDerivAt (signedDist (ball c R)) (-(‖x - c‖⁻¹ • innerSL ℝ (x - c))) x := by
  have hne : x - c ≠ 0 := sub_ne_zero.2 hx
  have h0 := ((hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const c)
  have h1 : HasFDerivAt (fun y : E => ‖y - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using h0
  have h2 := (h1.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).const_sub R
  rw [signedDist_ball_eq c hR]
  convert h2 using 1
  · funext y; rw [Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_sq (norm_nonneg _)]
    ext y
    simp
    field_simp

end Distance

section Ball

variable [Nontrivial E]

/-- **The ball is a `C²` domain.** -/
theorem isC2Domain_ball (c : E) {R : ℝ} (hR : 0 < R) : IsC2Domain (ball c R) := by
  refine ⟨isOpen_ball, isBounded_ball, {x | x ≠ c}, isOpen_ne, ?_, ?_⟩
  · rw [frontier_ball c hR.ne']
    intro x hx h
    rw [mem_sphere, h, dist_self] at hx
    exact hR.ne hx
  · rw [signedDist_ball_eq c hR]
    intro x hx
    exact (contDiffAt_const.sub ((contDiffAt_norm ℝ (sub_ne_zero.2 hx)).comp x
      (contDiffAt_id.sub contDiffAt_const))).contDiffWithinAt

/-- **The ball is a convex `C²` domain.** -/
theorem ball_isConvexC2Domain (c : E) {R : ℝ} (hR : 0 < R) :
    (ball c R).Nonempty ∧ Convex ℝ (ball c R) ∧ IsC2Domain (ball c R) :=
  ⟨nonempty_ball.2 hR, convex_ball c R, isC2Domain_ball c hR⟩

section Normal

variable [CompleteSpace E]

/-- The gradient of the signed distance to a ball away from its centre. -/
theorem hasGradientAt_signedDist_ball (c : E) {R : ℝ} (hR : 0 < R) {x : E} (hx : x ≠ c) :
    HasGradientAt (signedDist (ball c R)) (-(‖x - c‖⁻¹ • (x - c))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_signedDist_ball c hR hx using 1
  ext y
  simp

/-- **The outward normal of a ball is radial**: on the sphere, `-∇ signedDist = (1/R) (x - c)`,
a vector of norm `1`. -/
theorem neg_gradient_signedDist_ball (c : E) {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ sphere c R) :
    -gradient (signedDist (ball c R)) x = (1 / R) • (x - c) ∧
      ‖-gradient (signedDist (ball c R)) x‖ = 1 := by
  have hxc : x ≠ c := by
    rintro rfl
    rw [mem_sphere, dist_self] at hx
    exact hR.ne hx
  have hn : ‖x - c‖ = R := by rw [← dist_eq_norm]; exact hx
  have h := (hasGradientAt_signedDist_ball c hR hxc).gradient
  have h2 : -gradient (signedDist (ball c R)) x = (1 / R) • (x - c) := by
    rw [h, hn, neg_neg, one_div]
  refine ⟨h2, ?_⟩
  rw [h2, norm_smul, hn, norm_div, norm_one, Real.norm_eq_abs, abs_of_pos hR, one_div,
    inv_mul_cancel₀ hR.ne']

end Normal

end Ball

section Punctured

variable [Nontrivial E]

/-- **Sanity check.** The punctured ball is not a `C²` domain: near the removed centre its
oriented distance is `‖x - c‖`, which is not differentiable at `c`. -/
theorem not_isC2Domain_ball_diff_singleton (c : E) {R : ℝ} (hR : 0 < R) :
    ¬ IsC2Domain (ball c R \ {c}) := by
  rintro ⟨hopen, -, U, hU, hfU, hC⟩
  set Ω : Set E := ball c R \ {c} with hΩ
  have hcΩ : c ∉ Ω := fun h => h.2 rfl
  have hfr : frontier Ω ⊆ sphere c R ∪ {c} := by
    rw [hopen.frontier_eq]
    rintro x ⟨hcl, hnot⟩
    have hcb : x ∈ closedBall c R := by
      rw [← closure_ball c hR.ne']
      exact closure_mono sdiff_subset hcl
    by_cases hxc : x = c
    · exact Or.inr hxc
    · refine Or.inl (le_antisymm (mem_closedBall.1 hcb) ?_)
      by_contra hlt
      exact hnot ⟨mem_ball.2 (not_le.1 hlt), hxc⟩
  have hcF : c ∈ frontier Ω := by
    rw [hopen.frontier_eq]
    refine ⟨?_, hcΩ⟩
    obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one' ℝ)
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ht : 0 < min ε R / 2 := by have := lt_min hε hR; linarith
    have hn : ‖(min ε R / 2) • u‖ = min ε R / 2 := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have hle : min ε R / 2 < min ε R := by have := lt_min hε hR; linarith
    refine ⟨c + (min ε R / 2) • u, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
      exact lt_of_lt_of_le hle (min_le_right _ _)
    · intro h
      have h' : (min ε R / 2) • u = 0 := by simpa using h
      rw [← norm_eq_zero, hn] at h'
      exact ht.ne' h'
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hn]
      exact lt_of_lt_of_le hle (min_le_left _ _)
  have heq : signedDist Ω =ᶠ[nhds c] fun x => ‖x - c‖ := by
    filter_upwards [ball_mem_nhds c (half_pos hR)] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    by_cases hxc : x = c
    · rw [hxc]
      rw [signedDist_of_notMem_frontier_form hcΩ, (isClosed_frontier.mem_iff_infDist_zero
        ⟨c, hcF⟩).1 hcF]
      simp
    · have hxΩ : x ∈ Ω := ⟨mem_ball.2 (by rw [dist_eq_norm]; linarith), hxc⟩
      rw [signedDist_of_mem_frontier_form hxΩ]
      refine le_antisymm ((infDist_le_dist_of_mem hcF).trans (le_of_eq (dist_eq_norm _ _))) ?_
      rw [le_infDist ⟨c, hcF⟩]
      intro y hy
      rcases hfr hy with hy | hy
      · rw [mem_sphere] at hy
        have h1 := dist_triangle y x c
        rw [dist_comm y x] at h1
        rw [← dist_eq_norm] at hx ⊢
        linarith
      · rw [mem_singleton_iff.1 hy, dist_eq_norm]
  have hd : DifferentiableAt ℝ (signedDist Ω) c :=
    (hC.contDiffAt (hU.mem_nhds (hfU hcF))).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fun x => ‖x - c‖) c := hd.congr_of_eventuallyEq heq.symm
  have hd3 : DifferentiableAt ℝ (fun x : E => ‖x - c‖) (0 + c) := by simpa using hd2
  have hd4 := hd3.comp 0 (differentiableAt_id.add_const c)
  apply not_differentiableAt_norm_zero E
  convert hd4 using 1
  funext y; simp

end Punctured

end AnalysisBase.Domains
