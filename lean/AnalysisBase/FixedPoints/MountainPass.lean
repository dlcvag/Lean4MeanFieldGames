/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FixedPoints.Deformation

/-!
# Mountain Pass Theorem

This file formalizes the Ambrosetti–Rabinowitz Mountain Pass Theorem on a real Hilbert space,
following L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 8.5, Theorem 2
(printed pp. 505–506).

## Main declarations

* `AnalysisBase.FixedPoints.mountainPass_theorem`: Evans §8.5, Theorem 2 (p. 505).
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace AnalysisBase.FixedPoints

/-- **Theorem 2 (Mountain Pass Theorem)** (Evans, *Partial Differential Equations*, 2nd ed.,
Section 8.5, printed pp. 505–506):

Let `H` be a real Hilbert space and `I : H → ℝ` have Fréchet derivative
`InnerProductSpace.toDual ℝ H (I' u)` everywhere, with `I'` Lipschitz on bounded subsets of `H`
and satisfying the Palais–Smale condition. Assume:
- (i) `I 0 = 0`;
- (ii) there exist `r, α > 0` such that `α ≤ I u` whenever `‖u‖ = r`;
- (iii) there exists `v ∈ H` with `r < ‖v‖` and `I v ≤ 0`.

Define `Γ := {g : ℝ → H | ContinuousOn g [0, 1] ∧ g 0 = 0 ∧ g 1 = v}` and
`c := inf_{g ∈ Γ} sup_{t ∈ [0, 1]} I(g(t))`. Then `α ≤ c` and `c` is a critical value of `I`
(`∃ u : H, I u = c ∧ I' u = 0`). -/
theorem mountainPass_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {I : H → ℝ} {I' : H → H}
    (hI : ∀ u, HasFDerivAt I (InnerProductSpace.toDual ℝ H (I' u)) u)
    (hI'_lip : ∀ R > 0, ∃ L : ℝ≥0, LipschitzOnWith L I' (Metric.closedBall 0 R))
    (hPS : SatisfiesPalaisSmale I I')
    (hI0 : I 0 = 0)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hwall : ∀ u : H, ‖u‖ = r → α ≤ I u)
    {v : H} (hv_norm : r < ‖v‖) (hv_val : I v ≤ 0) :
    let Γ : Set (ℝ → H) := {g | ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧ g 0 = 0 ∧ g 1 = v}
    let c : ℝ := sInf {m : ℝ | ∃ g ∈ Γ, m = sSup (I '' (g '' Set.Icc (0 : ℝ) 1))}
    α ≤ c ∧ ∃ u : H, I u = c ∧ I' u = 0 := by
  intro Γ c
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun u => (hI u).continuousAt
  let S : Set ℝ := {m : ℝ | ∃ g ∈ Γ, m = sSup (I '' (g '' Set.Icc (0 : ℝ) 1))}
  -- Nonemptiness of S via the straight-line path t ↦ t • v
  have hS_ne : S.Nonempty := by
    let g₀ : ℝ → H := fun t => t • v
    have hg₀ : g₀ ∈ Γ := ⟨(continuous_id.smul continuous_const).continuousOn,
      by simp [g₀], by simp [g₀]⟩
    exact ⟨sSup (I '' (g₀ '' Set.Icc (0 : ℝ) 1)), g₀, hg₀, rfl⟩
  -- Every path g ∈ Γ crosses the sphere ‖u‖ = r, so sup_{t ∈ [0,1]} I(g(t)) ≥ α
  have hα_lb : ∀ m ∈ S, α ≤ m := by
    rintro _ ⟨g, ⟨hg_cont, hg0, hg1⟩, rfl⟩
    have hnorm_cont : ContinuousOn (fun t => ‖g t‖) (Set.Icc (0 : ℝ) 1) := hg_cont.norm
    have hr_mem : r ∈ Set.Icc ‖g 0‖ ‖g 1‖ := by
      rw [hg0, hg1, norm_zero]
      exact ⟨hr.le, hv_norm.le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc zero_le_one hnorm_cont hr_mem
    have hbdd_img : BddAbove (I '' (g '' Set.Icc (0 : ℝ) 1)) :=
      ((isCompact_Icc.image_of_continuousOn hg_cont).image_of_continuousOn
        hI_cont.continuousOn).bddAbove
    exact (hwall (g t₀) ht₀_eq).trans (le_csSup hbdd_img ⟨g t₀, ⟨t₀, ht₀_mem, rfl⟩, rfl⟩)
  have hS_bdd : BddBelow S := ⟨α, hα_lb⟩
  have hα_le_c : α ≤ c := le_csInf hS_ne hα_lb
  refine ⟨hα_le_c, ?_⟩
  -- Suppose for contradiction that c is not a critical value of I
  by_contra hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀_pos, hdef⟩ := deformation_theorem hI hI'_lip hPS hnot
  let ε : ℝ := min ε₀ (α / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (half_pos hα)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_half : ε ≤ α / 2 := min_le_right _ _
  obtain ⟨δ, η, hδ_pos, hδ_lt_ε, hη_cont, _, hη_fix, _, hη_push⟩ := hdef ε hε_pos hε_le_ε₀
  -- Pick a path g ∈ Γ with max_{t ∈ [0,1]} I(g(t)) < c + δ
  obtain ⟨m, ⟨g, ⟨hg_cont, hg0, hg1⟩, rfl⟩, hm_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hδ_pos)
  -- Deform g by η 1
  let gtilde : ℝ → H := fun t => η 1 (g t)
  have hgtilde_cont : ContinuousOn gtilde (Set.Icc (0 : ℝ) 1) := by
    have hpair : ContinuousOn (fun t : ℝ => ((1 : ℝ), g t)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk hg_cont
    exact hη_cont.comp hpair fun t _ => ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  have h0_out : (0 : H) ∉ I ⁻¹' Set.Icc (c - ε) (c + ε) := by
    simp only [Set.mem_preimage, Set.mem_Icc, hI0, not_and_or, not_le]
    exact Or.inl (by linarith)
  have hv_out : v ∉ I ⁻¹' Set.Icc (c - ε) (c + ε) := by
    simp only [Set.mem_preimage, Set.mem_Icc, not_and_or, not_le]
    exact Or.inl (by linarith)
  have hgtilde_mem : gtilde ∈ Γ := by
    refine ⟨hgtilde_cont, ?_, ?_⟩
    · dsimp [gtilde]; rw [hg0]; exact hη_fix 1 ⟨zero_le_one, le_rfl⟩ 0 h0_out
    · dsimp [gtilde]; rw [hg1]; exact hη_fix 1 ⟨zero_le_one, le_rfl⟩ v hv_out
  have hbdd_g : BddAbove (I '' (g '' Set.Icc (0 : ℝ) 1)) :=
    ((isCompact_Icc.image_of_continuousOn hg_cont).image_of_continuousOn
      hI_cont.continuousOn).bddAbove
  have hgtilde_le : sSup (I '' (gtilde '' Set.Icc (0 : ℝ) 1)) ≤ c - δ := by
    have hne : (I '' (gtilde '' Set.Icc (0 : ℝ) 1)).Nonempty :=
      ⟨I (gtilde 0), gtilde 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hgt_le : I (g t) ≤ c + δ :=
      (le_csSup hbdd_g ⟨g t, ⟨t, ht, rfl⟩, rfl⟩).trans hm_lt.le
    exact hη_push (g t) hgt_le
  have hc_le : c ≤ sSup (I '' (gtilde '' Set.Icc (0 : ℝ) 1)) :=
    csInf_le hS_bdd ⟨gtilde, hgtilde_mem, rfl⟩
  linarith

end AnalysisBase.FixedPoints
