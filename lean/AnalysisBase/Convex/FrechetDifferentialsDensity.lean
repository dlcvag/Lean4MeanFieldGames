/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetDifferentials
import AnalysisBase.Convex.FrechetTouching

/-!
# Density of Points with Nonempty Fréchet Sub- and Superdifferentials

This file formalizes Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`,
lines 491–507, proof lines 541–555) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*: for a continuous function `f` on an open set `Ω ⊆ ℝⁿ`, the sets
`{x ∈ Ω | (D⁺f(x)).Nonempty}` and `{x ∈ Ω | (D⁻f(x)).Nonempty}` are dense in `Ω` (and in
particular nonempty whenever `Ω` is nonempty).

The proof follows Tran's exact barrier argument: for `x₀ ∈ Ω` and `closedBall x₀ ε ⊆ Ω`, the
barrier `φ(x) = (ε² - ‖x - x₀‖²)⁻¹` blows up as `‖x - x₀‖ → ε⁻`, so `f - φ` attains its maximum
over `ball x₀ ε` at an interior point `y ∈ ball x₀ ε`, giving `∇φ(y) ∈ D⁺f(y)`.

## Main declarations

* `AnalysisBase.Convex.subset_closure_frechetSuperdiff_nonempty`: Proposition 1.10(d) (density of
  `Ω⁺`).
* `AnalysisBase.Convex.subset_closure_frechetSubdiff_nonempty`: Proposition 1.10(d) (density of
  `Ω⁻`).
* `AnalysisBase.Convex.nonempty_frechetSuperdiff_nonempty`: Proposition 1.10(d) (nonemptiness of
  `Ω⁺` when `Ω` is nonempty).
* `AnalysisBase.Convex.nonempty_frechetSubdiff_nonempty`: Proposition 1.10(d) (nonemptiness of
  `Ω⁻` when `Ω` is nonempty).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace AnalysisBase.Convex

section Helpers

variable {n : ℕ}

private lemma hasFDerivAt_barrier {x₀ y : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hy : y ∈ ball x₀ ε) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (ε ^ 2 - ‖z - x₀‖ ^ 2)⁻¹)
      (innerSL ℝ ((2 * (ε ^ 2 - ‖y - x₀‖ ^ 2)⁻¹ ^ 2) • (y - x₀))) y := by
  have hy_norm : ‖y - x₀‖ < ε := by simpa [mem_ball, dist_eq_norm] using hy
  have hε_pos : 0 < ε := lt_of_le_of_lt (norm_nonneg _) hy_norm
  have hden_pos : 0 < ε ^ 2 - ‖y - x₀‖ ^ 2 := by nlinarith [norm_nonneg (y - x₀)]
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id y).sub_const x₀
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z - x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
    have hc := (hasStrictFDerivAt_norm_sq (y - x₀)).hasFDerivAt.comp
      (f := fun z : EuclideanSpace ℝ (Fin n) => z - x₀) y hsub
    refine hc.congr_fderiv ?_
    ext v
    simp [smul_eq_mul, nsmul_eq_mul]
  have hdiff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ε ^ 2 - ‖z - x₀‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ (y - x₀))) y := by
    have h := (hasFDerivAt_const (ε ^ 2) y).fun_sub hsq
    exact h.congr_fderiv (by simp)
  have hinv := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt y hdiff
  refine hinv.congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, inv_pow]
  ring

end Helpers

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, lines 491–507):
Density of points with nonempty Fréchet superdifferential.**

For an open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, the set
`{x ∈ Ω | (frechetSuperdiff f x).Nonempty}` is dense in `Ω`. -/
theorem subset_closure_frechetSuperdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    Ω ⊆ closure {x ∈ Ω | (frechetSuperdiff f x).Nonempty} := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let ε : ℝ := min (r / 2) (r₁ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hr₁_pos)
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hε_lt_r₁ : ε < r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos)
  have hcl_sub : closedBall x₀ ε ⊆ Ω := (closedBall_subset_ball hε_lt_r₁).trans hr₁_sub
  have hball_sub : ball x₀ ε ⊆ Ω := ball_subset_closedBall.trans hcl_sub
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ ε).exists_bound_of_continuousOn (hf.mono hcl_sub)
  have hf_le_M : ∀ z ∈ closedBall x₀ ε, f z ≤ M := fun z hz =>
    (le_abs_self (f z)).trans (by simpa [Real.norm_eq_abs] using hM z hz)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => (ε ^ 2 - ‖z - x₀‖ ^ 2)⁻¹
  let C : ℝ := max (M - f x₀ + (ε ^ 2)⁻¹) 0 + 1
  have hC_pos : 0 < C := by positivity
  let η : ℝ := min (ε ^ 2 / 2) C⁻¹
  have hη_pos : 0 < η := lt_min (by positivity) (inv_pos.mpr hC_pos)
  have hη_lt_sq : η < ε ^ 2 := lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
  have hη_le_invC : η ≤ C⁻¹ := min_le_right _ _
  let δ : ℝ := Real.sqrt (ε ^ 2 - η)
  have hδ_sq : δ ^ 2 = ε ^ 2 - η := Real.sq_sqrt (by linarith)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_lt_ε : δ < ε := by
    rw [← Real.sqrt_sq hε_pos.le]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hclδ_sub_ball : closedBall x₀ δ ⊆ ball x₀ ε := closedBall_subset_ball hδ_lt_ε
  have hφ_cont : ContinuousOn φ (closedBall x₀ δ) := by
    intro z hz
    have hz_ball : z ∈ ball x₀ ε := hclδ_sub_ball hz
    have hz_norm : ‖z - x₀‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz_ball
    have hden_ne : ε ^ 2 - ‖z - x₀‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (z - x₀)]
    have hcont : ContinuousAt φ z :=
      (continuousAt_const.sub ((continuous_id.sub continuous_const).norm.pow 2).continuousAt).inv₀
        hden_ne
    exact hcont.continuousWithinAt
  have hdiff_cont : ContinuousOn (fun z => f z - φ z) (closedBall x₀ δ) :=
    (hf.mono (hclδ_sub_ball.trans hball_sub)).sub hφ_cont
  have hclδ_ne : (closedBall x₀ δ).Nonempty := ⟨x₀, mem_closedBall_self hδ_pos.le⟩
  obtain ⟨y, hy_mem, hy_max⟩ := (isCompact_closedBall x₀ δ).exists_isMaxOn hclδ_ne hdiff_cont
  have hy_ball : y ∈ ball x₀ ε := hclδ_sub_ball hy_mem
  have hy_Ω : y ∈ Ω := hball_sub hy_ball
  have hy_global : ∀ z ∈ ball x₀ ε, f z - φ z ≤ f y - φ y := by
    intro z hz
    by_cases hzδ : z ∈ closedBall x₀ δ
    · exact hy_max hzδ
    · have hz_gt : δ < ‖z - x₀‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hzδ
        exact hzδ
      have hz_lt : ‖z - x₀‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
      have hden_pos : 0 < ε ^ 2 - ‖z - x₀‖ ^ 2 := by nlinarith [norm_nonneg (z - x₀)]
      have hden_lt_η : ε ^ 2 - ‖z - x₀‖ ^ 2 < η := by nlinarith
      have hC_lt_φz : C < φ z := by
        have h1 : C ≤ η⁻¹ := by
          rw [← inv_inv C]
          exact inv_anti₀ hη_pos hη_le_invC
        have h2 : η⁻¹ < (ε ^ 2 - ‖z - x₀‖ ^ 2)⁻¹ := inv_strictAnti₀ hden_pos hden_lt_η
        exact lt_of_le_of_lt h1 h2
      have hfz_le : f z ≤ M := hf_le_M z (ball_subset_closedBall hz)
      have hx₀_le : f x₀ - φ x₀ ≤ f y - φ y := hy_max (mem_closedBall_self hδ_pos.le)
      have hφx₀ : φ x₀ = (ε ^ 2)⁻¹ := by simp [φ]
      have hC_ge : M - f x₀ + (ε ^ 2)⁻¹ + 1 ≤ C := by
        dsimp only [C]
        linarith [le_max_left (M - f x₀ + (ε ^ 2)⁻¹) 0]
      linarith
  have hlocal_max : IsLocalMax (fun z => f z - φ z) y := by
    filter_upwards [isOpen_ball.mem_nhds hy_ball] with z hz
    exact hy_global z hz
  have hp_mem : (2 * (ε ^ 2 - ‖y - x₀‖ ^ 2)⁻¹ ^ 2) • (y - x₀) ∈ frechetSuperdiff f y :=
    mem_frechetSuperdiff_of_hasFDerivAt_isLocalMax (hasFDerivAt_barrier hy_ball) hlocal_max
  refine ⟨y, ⟨hy_Ω, _, hp_mem⟩, ?_⟩
  rw [dist_comm]
  exact lt_trans (mem_ball.mp hy_ball) hε_lt_r

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, lines 491–507):
Density of points with nonempty Fréchet subdifferential.**

For an open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, the set
`{x ∈ Ω | (frechetSubdiff f x).Nonempty}` is dense in `Ω`. -/
theorem subset_closure_frechetSubdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    Ω ⊆ closure {x ∈ Ω | (frechetSubdiff f x).Nonempty} := by
  have hneg : ContinuousOn (fun y => -f y) Ω := hf.neg
  have hsup := subset_closure_frechetSuperdiff_nonempty hΩ hneg
  have heq : {x ∈ Ω | (frechetSuperdiff (fun y => -f y) x).Nonempty} =
      {x ∈ Ω | (frechetSubdiff f x).Nonempty} := by
    ext x
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨-p, ?_⟩
      rw [mem_frechetSubdiff]
      have h := (isSupergradient_iff_neg_isSubgradient_neg (fun y => -f y) x p).mp hp
      simpa using h
    · rintro ⟨p, hp⟩
      refine ⟨-p, ?_⟩
      rw [mem_frechetSuperdiff, isSupergradient_iff_neg_isSubgradient_neg]
      simpa using hp
  rwa [heq] at hsup

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, line 504):
Nonemptiness of points with nonempty Fréchet superdifferential.**

For a nonempty open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, there exists
`x ∈ Ω` with `(frechetSuperdiff f x).Nonempty`. -/
theorem nonempty_frechetSuperdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    {x ∈ Ω | (frechetSuperdiff f x).Nonempty}.Nonempty := by
  rcases hΩ_ne with ⟨x₀, hx₀⟩
  have hmem := subset_closure_frechetSuperdiff_nonempty hΩ hf hx₀
  obtain ⟨y, hy, _⟩ := Metric.mem_closure_iff.mp hmem 1 zero_lt_one
  exact ⟨y, hy⟩

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, line 504):
Nonemptiness of points with nonempty Fréchet subdifferential.**

For a nonempty open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, there exists
`x ∈ Ω` with `(frechetSubdiff f x).Nonempty`. -/
theorem nonempty_frechetSubdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    {x ∈ Ω | (frechetSubdiff f x).Nonempty}.Nonempty := by
  rcases hΩ_ne with ⟨x₀, hx₀⟩
  have hmem := subset_closure_frechetSubdiff_nonempty hΩ hf hx₀
  obtain ⟨y, hy, _⟩ := Metric.mem_closure_iff.mp hmem 1 zero_lt_one
  exact ⟨y, hy⟩

end AnalysisBase.Convex
