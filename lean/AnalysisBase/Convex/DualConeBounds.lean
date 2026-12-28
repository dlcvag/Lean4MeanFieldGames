/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Interfaces
import AnalysisBase.Convex.Subgradients
import AnalysisBase.Spec.Convex.Lagrangian

/-! # Dual-norm bounds and polar cones

Supporting lemmas for `AnalysisBase.Convex.PerturbationLagrangian` (Ekeland and Témam 1999,
Chapter VI, Section 4): a bound of a continuous linear functional on a ball controls its dual norm,
a point outside a closed convex cone is separated from it by an element of the polar cone, and a
convex cone is closed under addition.

All declarations live in the namespace `AnalysisBase.Convex.PerturbationLagrangian`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set

namespace AnalysisBase.Convex.PerturbationLagrangian

/-- If `pStar (w) ≤ C` on the sphere of radius `r > 0` (along `±(r / ‖y‖) • y`), then
`‖pStar‖ ≤ C / r`. -/
lemma opNorm_le_of_bound_on_ball {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (pStar : StrongDual ℝ Y) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hball : ∀ p : Y, ‖p‖ ≤ r → pStar p ≤ C) :
    ‖pStar‖ ≤ C / r := by
  refine pStar.opNorm_le_bound (div_nonneg hC hr.le) fun y => ?_
  by_cases hy : y = 0
  · subst hy; simp
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h_dir : ∀ s : ℝ, |s| = 1 → pStar ((s * r / ‖y‖) • y) ≤ C := by
    intro s hs
    apply hball
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hs, one_mul,
      abs_of_pos hr, abs_of_pos hy_pos, div_mul_cancel₀ r hy_pos.ne']
  have h1 := h_dir 1 (by norm_num)
  have h2 := h_dir (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, neg_div, map_smul, smul_eq_mul] at h1 h2
  have h_abs : (r / ‖y‖) * |pStar y| ≤ C := by
    rcases le_total 0 (pStar y) with hpy | hpy
    · rwa [abs_of_nonneg hpy]
    · rw [abs_of_nonpos hpy]; linarith
  rw [Real.norm_eq_abs]
  have h_mul := mul_le_mul_of_nonneg_right h_abs (norm_nonneg y)
  have hcancel : (r / ‖y‖) * |pStar y| * ‖y‖ = |pStar y| * r := by
    calc
      (r / ‖y‖) * |pStar y| * ‖y‖ = |pStar y| * ((r / ‖y‖) * ‖y‖) := by ring
      _ = |pStar y| * r := by rw [div_mul_cancel₀ r hy_pos.ne']
  rw [hcancel] at h_mul
  have hdiv := (le_div_iff₀ hr).mpr h_mul
  linarith [div_mul_eq_mul_div C r ‖y‖]

/-- A point outside a nonempty closed convex cone is strictly separated from it by a functional that
is nonnegative on the cone (an element of the polar cone) and negative at the point. -/
lemma exists_dual_cone_neg_of_notMem {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t • y ∈ C) {z : Y} (hz : z ∉ C) :
    ∃ pStar : StrongDual ℝ Y, (∀ y ∈ C, 0 ≤ pStar y) ∧ pStar z < 0 := by
  have ⟨y₀, hy₀⟩ := hC_ne
  have h0_mem : (0 : Y) ∈ C := by simpa using hC_cone y₀ hy₀ 0 le_rfl
  obtain ⟨f, u, hfC, hfz⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hz
  have hu_pos : 0 < u := by simpa using hfC 0 h0_mem
  refine ⟨-f, fun y hy => ?_, by simp only [neg_apply]; linarith⟩
  by_contra! h_neg
  have hfy_pos : 0 < f y := by simpa using h_neg
  let t : ℝ := u / f y + 1
  have hlt := hfC (t • y) (hC_cone y hy t (by positivity))
  rw [map_smul, smul_eq_mul] at hlt
  have hcalc : t * f y = u + f y := by
    dsimp [t]
    rw [add_mul, one_mul, div_mul_cancel₀ u hfy_pos.ne']
  linarith

/-- A convex cone is closed under addition. -/
lemma cone_add_mem {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {C : Set Y} (hC_conv : Convex ℝ C)
    (hC_cone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t • y ∈ C)
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := by
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ C :=
    hC_conv hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := hC_cone _ hmid 2 (by norm_num)
  rwa [show (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y by module] at h2

end AnalysisBase.Convex.PerturbationLagrangian
