/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.QuadraticSupConvolution
import AnalysisBase.Convex.SupergradientOperations

/-!
# Superdifferentials of Quadratic Sup-Convolutions

This file formalizes Proposition F.2(iii) (`appendix-sup-convolution.tex`, lines 56–59; proof at
lines 83–109) from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, together
with its inf-convolution dual via `-u`.

## Main results

* `exists_quadraticSupConvolution_eq_sub`: for upper semicontinuous bounded `u` and `ε > 0`, the
  supremum defining `quadraticSupConvolution ε u x` is attained at some `y` with
  `‖y - x‖² / (2 * ε) ≤ 2 * M`.
* `quadraticSupConvolution_isSupergradient_norm_le_and_shift`: Proposition F.2(iii): if
  `p ∈ D⁺ u^ε(x)`, then `‖p‖ ≤ 2 * √(M / ε)` and `p ∈ D⁺ u(x + ε • p)`.
* `quadraticInfConvolution_neg_isSupergradient_norm_le_and_shift`: inf-convolution dual stated
  via `-u` and `IsSupergradient`.
-/

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma hasGradientAt_norm_sub_sq_div {n : ℕ} (y₀ z : E n) {ε : ℝ} (hε : ε ≠ 0) :
    HasGradientAt (fun w : E n => ‖w - y₀‖ ^ 2 / (2 * ε)) ((1 / ε) • (z - y₀)) z := by
  have hfun : (fun w : E n => ‖w - y₀‖ ^ 2 / (2 * ε)) = fun w => (2 * ε)⁻¹ • ‖w - y₀‖ ^ 2 :=
    funext fun w => by rw [smul_eq_mul, div_eq_inv_mul]
  rw [hfun, HasGradientAt, HasGradientAtFilter]
  refine ((hasFDerivAt_norm_sub_sq y₀ z).const_smul (2 * ε)⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    inner_smul_left, conj_trivial, smul_eq_mul]
  field_simp [hε]

private lemma exists_global_max_hasGradientAt_of_isSupergradient {n : ℕ} {v : E n → ℝ} {x₀ p : E n}
    (hp : IsSupergradient v x₀ p) :
    ∃ φ : E n → ℝ, HasGradientAt φ p x₀ ∧ ∀ x, v x - φ x ≤ v x₀ - φ x₀ := by
  refine ⟨fun x => max (v x) (v x₀ + ⟪p, x - x₀⟫), ?_, ?_⟩
  · change HasFDerivAt (fun x => max (v x) (v x₀ + ⟪p, x - x₀⟫))
      (InnerProductSpace.toDual ℝ (E n) p) x₀
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hp c hc] with h hh
    have h0 : max (v x₀) (v x₀ + ⟪p, x₀ - x₀⟫) = v x₀ := by simp
    have hsub : x₀ + h - x₀ = h := add_sub_cancel_left x₀ h
    simp only [InnerProductSpace.toDual_apply_apply, h0, hsub]
    have hdiff : max (v (x₀ + h)) (v x₀ + ⟪p, h⟫) - v x₀ - ⟪p, h⟫ =
        max (v (x₀ + h) - v x₀ - ⟪p, h⟫) 0 := by
      rw [sub_sub, ← max_sub_sub_right]
      simp [sub_sub]
    rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by positivity)
  · intro x
    dsimp only
    have h0 : max (v x₀) (v x₀ + ⟪p, x₀ - x₀⟫) = v x₀ := by simp
    rw [h0, sub_self, sub_nonpos]
    exact le_max_left _ _

/-- **Attainment of the quadratic sup-convolution** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `appendix-sup-convolution.tex`, lines 86–93):
If `ε > 0`, `u` is upper semicontinuous, and `|u y| ≤ M` for all `y`, then for every `x` there
exists `y` achieving `u^ε(x) = u(y) - ‖y - x‖² / (2 * ε)` with `‖y - x‖² / (2 * ε) ≤ 2 * M`. -/
theorem exists_quadraticSupConvolution_eq_sub {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (husc : UpperSemicontinuous u)
    (hbound : ∀ y, |u y| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y, quadraticSupConvolution ε u x = u y - ‖y - x‖ ^ 2 / (2 * ε) ∧
      ‖y - x‖ ^ 2 / (2 * ε) ≤ 2 * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (u x)) (hbound x)
  let R : ℝ := 2 * Real.sqrt (M * ε) + 1
  have hR_pos : 0 < R := by positivity
  let g : E n → ℝ := fun y => u y - ‖y - x‖ ^ 2 / (2 * ε)
  have hg_usc : UpperSemicontinuous g := by
    have hpen : Continuous (fun y : E n => -(‖y - x‖ ^ 2 / (2 * ε))) := by fun_prop
    have hsum : g = fun y => u y + -(‖y - x‖ ^ 2 / (2 * ε)) := by
      ext y; simp [g, sub_eq_add_neg]
    rw [hsum]
    exact husc.add hpen.upperSemicontinuous
  have hne : (closedBall x R).Nonempty := ⟨x, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    (hg_usc.upperSemicontinuousOn (closedBall x R)).exists_isMaxOn hne (isCompact_closedBall x R)
  have hy₀_glob : ∀ y : E n, g y ≤ g y₀ := by
    intro y
    by_cases hy : y ∈ closedBall x R
    · exact hy₀_max hy
    · have hgt : R < ‖y - x‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy
      have hsq_gt : 4 * M * ε < ‖y - x‖ ^ 2 := by
        have h1 : 2 * Real.sqrt (M * ε) < ‖y - x‖ := by dsimp only [R] at hgt; linarith
        have h2 : (2 * Real.sqrt (M * ε)) ^ 2 < ‖y - x‖ ^ 2 :=
          sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (M * ε)]) h1
        have h3 : (2 * Real.sqrt (M * ε)) ^ 2 = 4 * M * ε := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        linarith
      have hpen_gt : 2 * M < ‖y - x‖ ^ 2 / (2 * ε) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]
        linarith
      have huy_le : u y ≤ M := (abs_le.mp (hbound y)).2
      have hux_ge : -M ≤ u x := (abs_le.mp (hbound x)).1
      have hgx : g x = u x := by simp [g]
      have hgx_le : g x ≤ g y₀ := hy₀_max (Metric.mem_closedBall_self hR_pos.le)
      have hgy_lt : g y < g x := by dsimp only [g]; linarith
      linarith
  have hsup_eq : quadraticSupConvolution ε u x = g y₀ := by
    apply le_antisymm
    · exact ciSup_le hy₀_glob
    · have hbdd : BddAbove (Set.range g) := ⟨g y₀, by rintro _ ⟨y, rfl⟩; exact hy₀_glob y⟩
      exact le_ciSup hbdd y₀
  have hctl : ‖y₀ - x‖ ^ 2 / (2 * ε) ≤ 2 * M := by
    have h1 : -M ≤ quadraticSupConvolution ε u x := by
      have hb := quadraticSupConvolution_bounds hε hbound x
      linarith [hb.1, hb.2.1]
    have h2 : u y₀ ≤ M := (abs_le.mp (hbound y₀)).2
    dsimp only [g] at hsup_eq
    linarith
  exact ⟨y₀, hsup_eq, hctl⟩

/-- **Proposition F.2(iii)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 56–59; proof at lines 83–109):
If `ε > 0`, `u` is upper semicontinuous, `|u y| ≤ M` for all `y`, and `p ∈ D⁺ u^ε(x)`, then
`‖p‖ ≤ 2 * √(M / ε)` and `p ∈ D⁺ u(x + ε • p)`. -/
theorem quadraticSupConvolution_isSupergradient_norm_le_and_shift {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (husc : UpperSemicontinuous u)
    (hbound : ∀ y, |u y| ≤ M) {x p : EuclideanSpace ℝ (Fin n)}
    (hp : IsSupergradient (quadraticSupConvolution ε u) x p) :
    ‖p‖ ≤ 2 * Real.sqrt (M / ε) ∧ IsSupergradient u (x + ε • p) p := by
  -- Step 1: test function φ with Dφ(x) = p such that u^ε - φ has a global max at x
  obtain ⟨φ, hφ_grad, hφ_max⟩ := exists_global_max_hasGradientAt_of_isSupergradient hp
  -- Step 2: attainment of u^ε(x) at y₀ with ‖y₀ - x‖² / (2ε) ≤ 2M
  obtain ⟨y₀, hy₀_eq, hy₀_ctl⟩ := exists_quadraticSupConvolution_eq_sub hε husc hbound x
  -- Step 3: auxiliary function Φ(z, y) = u(y) - ‖y - z‖² / (2ε) - φ(z) has global max at (x, y₀)
  let Φ : E n → E n → ℝ := fun z y => u y - ‖y - z‖ ^ 2 / (2 * ε) - φ z
  have hΦ_max : ∀ z y : E n, Φ z y ≤ Φ x y₀ := by
    intro z y
    have hbdd : BddAbove (Set.range fun w : E n => u w - ‖w - z‖ ^ 2 / (2 * ε)) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨w, rfl⟩
      have hu : u w ≤ M := (abs_le.mp (hbound w)).2
      have hsq : 0 ≤ ‖w - z‖ ^ 2 / (2 * ε) := by positivity
      linarith
    have hle_sup : u y - ‖y - z‖ ^ 2 / (2 * ε) ≤ quadraticSupConvolution ε u z :=
      le_ciSup hbdd y
    have hmax_z : quadraticSupConvolution ε u z - φ z ≤ quadraticSupConvolution ε u x - φ x :=
      hφ_max z
    dsimp only [Φ]
    linarith [hy₀_eq]
  -- Step 4a: z ↦ Φ(z, y₀) has a global max at x, so Dφ(x) = (y₀ - x) / ε
  have hp_eq : p = (1 / ε) • (y₀ - x) := by
    have hloc_x : IsLocalMax (fun z => Φ z y₀) x :=
      Filter.Eventually.of_forall fun z => hΦ_max z y₀
    have hgrad_pen : HasGradientAt (fun z : E n => ‖y₀ - z‖ ^ 2 / (2 * ε))
        ((1 / ε) • (x - y₀)) x := by
      have hfun : (fun z : E n => ‖y₀ - z‖ ^ 2 / (2 * ε)) = fun z => ‖z - y₀‖ ^ 2 / (2 * ε) := by
        ext z; rw [norm_sub_rev]
      rw [hfun]
      exact hasGradientAt_norm_sub_sq_div y₀ x hε.ne'
    have hgrad_Φ : HasFDerivAt (fun z : E n => Φ z y₀)
        (InnerProductSpace.toDual ℝ (E n) (-(1 / ε) • (x - y₀) - p)) x := by
      have h1 := (hasFDerivAt_const (u y₀) x).sub hgrad_pen
      have h2 := h1.sub hφ_grad
      refine h2.congr_fderiv ?_
      ext v
      simp [neg_smul]
    have hzero : InnerProductSpace.toDual ℝ (E n) (-(1 / ε) • (x - y₀) - p) = 0 :=
      hloc_x.hasFDerivAt_eq_zero hgrad_Φ
    have hvzero : -(1 / ε) • (x - y₀) - p = 0 :=
      (InnerProductSpace.toDual ℝ (E n)).injective (by simpa using hzero)
    have hneg : -(1 / ε) • (x - y₀) = (1 / ε) • (y₀ - x) := by
      rw [neg_smul, ← smul_neg, neg_sub]
    rw [hneg, sub_eq_zero] at hvzero
    exact hvzero.symm
  -- Step 4b: y ↦ Φ(x, y) has a global max at y₀, so (y₀ - x) / ε ∈ D⁺ u(y₀)
  have hp_sup : IsSupergradient u y₀ p := by
    have hloc_y : IsLocalMax (fun y => u y - (‖y - x‖ ^ 2 / (2 * ε) + φ x)) y₀ := by
      refine Filter.Eventually.of_forall fun y => ?_
      have h := hΦ_max x y
      dsimp only [Φ] at h
      linarith
    have hgrad_y : HasGradientAt (fun y : E n => ‖y - x‖ ^ 2 / (2 * ε) + φ x) p y₀ := by
      rw [hp_eq]
      exact (hasGradientAt_norm_sub_sq_div x y₀ hε.ne').add_const (φ x)
    exact isSupergradient_of_isLocalMax_sub hloc_y hgrad_y
  -- Step 5: y₀ = x + ε • p and ‖p‖ ≤ 2 √(M / ε)
  have hy₀_eq_shift : y₀ = x + ε • p := by
    rw [hp_eq, smul_smul, mul_one_div_cancel hε.ne', one_smul, add_sub_cancel]
  have hnorm_p : ‖p‖ ≤ 2 * Real.sqrt (M / ε) := by
    have hM : 0 ≤ M := le_trans (abs_nonneg (u x)) (hbound x)
    have hsq_le : ‖p‖ ^ 2 ≤ (2 * Real.sqrt (M / ε)) ^ 2 := by
      have hsub : y₀ - x = ε • p := by rw [hy₀_eq_shift, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow] at hy₀_ctl
      have h1 : ε ^ 2 * ‖p‖ ^ 2 ≤ 4 * M * ε := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hy₀_ctl
        linarith
      have h2 : ‖p‖ ^ 2 ≤ 4 * (M / ε) := by
        rw [mul_div_assoc', le_div_iff₀ hε]
        have h3 : ε * (ε * ‖p‖ ^ 2) ≤ ε * (4 * M) := by linarith
        nlinarith
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hrhs_nonneg : 0 ≤ 2 * Real.sqrt (M / ε) := by positivity
    nlinarith [sq_nonneg (‖p‖ - 2 * Real.sqrt (M / ε)), norm_nonneg p]
  rw [hy₀_eq_shift] at hp_sup
  exact ⟨hnorm_p, hp_sup⟩

/-- Inf-convolution dual of Proposition F.2(iii) (`appendix-sup-convolution.tex`, lines 39–59):
If `ε > 0`, `u` is lower semicontinuous, `|u y| ≤ M` for all `y`, and `-p ∈ D⁺(-u_ε)(x)`, then
`‖p‖ ≤ 2 * √(M / ε)` and `-p ∈ D⁺(-u)(x - ε • p)`. -/
theorem quadraticInfConvolution_neg_isSupergradient_norm_le_and_shift {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hlsc : LowerSemicontinuous u)
    (hbound : ∀ y, |u y| ≤ M) {x p : EuclideanSpace ℝ (Fin n)}
    (hp : IsSupergradient (-quadraticInfConvolution ε u) x (-p)) :
    ‖p‖ ≤ 2 * Real.sqrt (M / ε) ∧ IsSupergradient (-u) (x - ε • p) (-p) := by
  have husc : UpperSemicontinuous (-u) := hlsc.neg
  have hneg_bound : ∀ y, |(-u) y| ≤ M := fun y => by simpa using hbound y
  have hfun : -quadraticInfConvolution ε u = quadraticSupConvolution ε (-u) := by
    ext z
    simp [quadraticInfConvolution_eq_neg_quadraticSupConvolution]
  rw [hfun] at hp
  obtain ⟨hnorm, hsup⟩ :=
    quadraticSupConvolution_isSupergradient_norm_le_and_shift hε husc hneg_bound hp
  rw [norm_neg] at hnorm
  rw [smul_neg, ← sub_eq_add_neg] at hsup
  exact ⟨hnorm, hsup⟩

end AnalysisBase.Convex
