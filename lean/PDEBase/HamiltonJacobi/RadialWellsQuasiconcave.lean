/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.RadialWellsBranches

/-!
# Quasiconvex Step 2, quasiconcave Step 3, and truncated increasing radial branches

Helper module for `EffectiveHamiltonianTwoWells` and `EffectiveHamiltonianRadialWells`:
* `radial_step2_quasiconvex`: restates Step 2 of Theorem 4.28 (`EffectiveHamiltonianOneWell.lean`,
  lines 154–177) for general radial radius `‖q‖ < R`.
* `radial_step3_quasiconcave`: restates Step 3 of Theorem 4.28 (`EffectiveHamiltonianOneWell.lean`,
  lines 179–215) using the direct inequality `∀ q, 0 ≤ H̃₂ q → H q ≤ H̃₂ q` instead of `U`-based
  equality, as needed for two wells (`chapter-periodic.tex`, lines 1950–1978) and multi-well
  induction (`lines 2108–2126`).
* `effectiveHamiltonian_eq_max_of_trunc_increasing`: effective Hamiltonian formula for a truncated
  strictly increasing radial Hamiltonian `max (f ‖q‖) (f R) - V y`, used in Step 6 (`m ≥ 2`).

No new `def` is introduced.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains AnalysisBase.Convex

open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Quasiconvex upper bound (Step 2 of Theorem 4.28 / Lemma 4.34)**: if `H₁` is quasiconvex and
even, agrees with `H` for `R ≤ ‖q‖`, and is `< 0` for `‖q‖ < R`, while `W ≥ 0`, then `0 ≤ H̄₁ p`
implies `H̄ p ≤ H̄₁ p`.
(Restated from private `oneWell_step2` in `EffectiveHamiltonianOneWell.lean`.) -/
lemma radial_step2_quasiconvex {n : ℕ} {H H₁ W : E n → ℝ} {R : ℝ}
    (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁) (hH₁_even : ∀ q, H₁ (-q) = H₁ q)
    (hH₁_out : ∀ q, R ≤ ‖q‖ → H₁ q = H q) (hH₁_in : ∀ q, ‖q‖ < R → H₁ q < 0)
    (hWnn : ∀ y, 0 ≤ W y)
    (hHW : IsPeriodicCoerciveHamiltonian (fun y q => H q - W y))
    (hH₁W : IsPeriodicCoerciveHamiltonian (fun y q => H₁ q - W y))
    {p : E n} (hpos : 0 ≤ effectiveHamiltonian hH₁W p) :
    effectiveHamiltonian hHW p ≤ effectiveHamiltonian hH₁W p := by
  have heven := hH₁W.effectiveHamiltonian_neg_of_quasiconvex
    (fun y => quasiconvexOn_sub_const_radial hH₁_qconv (W y)) (fun y q => by simp [hH₁_even]) p
  obtain ⟨c₁, v, L, hvL, hvP, -, hvSol⟩ := hH₁W.exists_lipschitz_cell_solution (-p)
  have hc₁ : effectiveHamiltonian hH₁W p = c₁ := heven.symm.trans
    (effectiveHamiltonian_eq_of_isCellConstant hH₁W (-p) ⟨v, hvL.continuous, hvP, hvSol⟩)
  rw [hc₁]
  refine (hHW.isLeast_effectiveHamiltonian p).2
    ⟨-v, hvL.continuous.neg, fun k y => by simp only [Pi.neg_apply, hvP k y], ?_⟩
  intro y _ q hq
  rw [frechetSuperdiffWithin_univ] at hq
  have heq := hH₁W.eq_of_mem_frechetSubdiff_of_quasiconvex
    (fun z => quasiconvexOn_sub_const_radial hH₁_qconv (W z)) hvL hvSol
    ((frechetSubdiff_neg_iff v y (-q)).mp (by simpa using hq))
  have harg : -p + -q = -(p + q) := by abel
  rw [harg, hH₁_even] at heq
  have hR_le : R ≤ ‖p + q‖ := by
    by_contra hlt
    exact absurd (hH₁_in _ (not_le.mp hlt)) (not_lt.mpr (by linarith [hWnn y]))
  change H (p + q) - W y - c₁ ≤ 0
  rw [← hH₁_out _ hR_le]
  linarith

/-- **Quasiconcave upper bound (Step 3 of Theorem 4.28 / Lemma 4.34)**: if `H̃₂` is continuous,
quasiconcave, tends to `-∞`, dominates `H` wherever `H̃₂ q ≥ 0`, and `W ≥ 0` is continuous and
periodic, then any cell constant `c₂ ≥ 0` of `H̃₂ - W` at `p` satisfies `H̄ p ≤ c₂`.
(Restated from private `oneWell_step3` in `EffectiveHamiltonianOneWell.lean`.) -/
lemma radial_step3_quasiconcave {n : ℕ} {H Htilde₂ W : E n → ℝ}
    (hHtilde₂_cont : Continuous Htilde₂) (hHtilde₂_qconc : QuasiconcaveOn ℝ Set.univ Htilde₂)
    (hHtilde₂_lim : Tendsto Htilde₂ (cocompact (E n)) atBot)
    (hHtilde₂_ge : ∀ q, 0 ≤ Htilde₂ q → H q ≤ Htilde₂ q)
    (hW : Continuous W) (hWp : IsPeriodic W) (hWnn : ∀ y, 0 ≤ W y)
    (hHW : IsPeriodicCoerciveHamiltonian (fun y q => H q - W y))
    {p : E n} {c₂ : ℝ} (hc₂ : IsCellConstant (fun y q => Htilde₂ q - W y) p c₂)
    (hpos : 0 ≤ c₂) :
    effectiveHamiltonian hHW p ≤ c₂ := by
  obtain ⟨v, L, hvL, hvP, -, hvSol⟩ :=
    exists_lipschitz_cell_solution_of_antiCoercive hHtilde₂_cont hHtilde₂_lim hW hWp p hc₂
  let K' : E n → E n → ℝ := fun y q => -Htilde₂ (-q) + W y
  have hK' := isPeriodicCoerciveHamiltonian_reflect_anti_radial hHtilde₂_cont hHtilde₂_lim hW hWp
  have hv_neg_lip : LipschitzWith L (-v) := by
    rw [lipschitzWith_iff_dist_le_mul]
    exact fun a b => by simpa [Real.dist_eq, abs_sub_comm] using hvL.dist_le_mul a b
  have hv_neg_sol : IsCellSolution K' (-p) (-c₂) (-v) := by
    refine ⟨?_, ?_⟩ <;> intro y _ q hq
    · rw [frechetSuperdiffWithin_univ] at hq
      have hge := hvSol.2.nonneg trivial ((frechetSubdiff_neg_iff v y (-q)).mp (by simpa using hq))
      have harg : -(-p + q) = p + -q := by abel
      change K' y (-p + q) - -c₂ ≤ 0
      dsimp only [K']
      rw [harg]
      linarith
    · rw [frechetSubdiffWithin_univ] at hq
      have hle := hvSol.1.le_zero trivial (by simpa using (frechetSubdiff_neg_iff (-v) y q).mpr hq)
      have harg : -(-p + q) = p + -q := by abel
      change 0 ≤ K' y (-p + q) - -c₂
      dsimp only [K']
      rw [harg]
      linarith
  refine (hHW.isLeast_effectiveHamiltonian p).2 ⟨v, hvL.continuous, hvP, ?_⟩
  intro y _ q hq
  rw [frechetSuperdiffWithin_univ] at hq
  have hq' : -q ∈ frechetSubdiff (-v) y := by
    simpa using (frechetSubdiff_neg_iff (-v) y (-q)).mp (by simpa [neg_neg] using hq)
  have heq := hK'.eq_of_mem_frechetSubdiff_of_quasiconvex
    (fun z => quasiconvexOn_reflect_add_radial hHtilde₂_qconc (W z)) hv_neg_lip hv_neg_sol hq'
  have harg : -p + -q = -(p + q) := by abel
  rw [harg, neg_neg] at heq
  have hHtilde₂_nn : 0 ≤ Htilde₂ (p + q) := by
    have : Htilde₂ (p + q) = W y + c₂ := by linarith
    linarith [hWnn y]
  have hH_le := hHtilde₂_ge (p + q) hHtilde₂_nn
  change H (p + q) - W y - c₂ ≤ 0
  linarith

/-- **Truncated strictly increasing radial branch**: for a continuous strictly increasing
`f : [0, ∞) → ℝ` with `f → +∞` and `R ≥ 0`, the effective Hamiltonian of
`max (f ‖q‖) (f R) - V y` is `max (H̄_f p) (f R - min V)`. -/
lemma effectiveHamiltonian_eq_max_of_trunc_increasing {n : ℕ} {f : ℝ → ℝ} {V : E n → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    (hf_lim : Tendsto f atTop atTop) {R : ℝ} (hR : 0 ≤ R)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ : E n} (hy₀ : ∀ y, V y₀ ≤ V y)
    (hH_coerc : IsPeriodicCoerciveHamiltonian (fun y q => max (f ‖q‖) (f R) - V y))
    (hfV_coerc : IsPeriodicCoerciveHamiltonian (fun y q => f ‖q‖ - V y))
    (p : E n) :
    effectiveHamiltonian hH_coerc p = max (effectiveHamiltonian hfV_coerc p) (f R - V y₀) := by
  let W : E n → ℝ := fun y => V y - V y₀
  have hW_cont : Continuous W := hV.sub continuous_const
  have hW_per : IsPeriodic W := fun k y => by simp only [W, hVp k y]
  have hW_nn : ∀ y, 0 ≤ W y := fun y => sub_nonneg.mpr (hy₀ y)
  have hWy₀ : W y₀ = 0 := sub_self (V y₀)
  let g : ℝ → ℝ := fun r => f r - f R
  have hg_cont : ContinuousOn g (Ici 0) := hf_cont.sub continuousOn_const
  have hg_mono : StrictMonoOn g (Ici 0) :=
    fun a ha b hb hab => sub_lt_sub_right (hf_mono ha hb hab) _
  have hg_lim : Tendsto g atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hf_lim (M + f R)
    exact ⟨N, fun r hr => by dsimp only [g]; linarith [hN r hr]⟩
  let H : E n → ℝ := fun q => max (g ‖q‖) 0
  let H₁ : E n → ℝ := fun q => g ‖q‖
  let a : ℝ := f R - V y₀
  have hH_shift : (fun y q => max (f ‖q‖) (f R) - V y) = fun y q => (H q - W y) + a := by
    ext y q
    dsimp only [H, g, W, a]
    have hmax : max (f ‖q‖ - f R) 0 = max (f ‖q‖) (f R) - f R := by
      rw [← sub_self (f R), ← max_sub_sub_right (f ‖q‖) (f R) (f R), sub_self]
    rw [hmax]
    ring
  have hH₁_shift : (fun y q => f ‖q‖ - V y) = fun y q => (H₁ q - W y) + a := by
    ext y q
    dsimp only [H₁, g, W, a]
    ring
  have hHW : IsPeriodicCoerciveHamiltonian (fun y q => H q - W y) := by
    have hG : ContinuousOn (fun r => max (g r) 0) (Ici 0) := hg_cont.sup continuousOn_const
    have hG_lim : Tendsto (fun r => max (g r) 0) atTop atTop :=
      tendsto_atTop_mono (fun r => le_max_left _ _) hg_lim
    exact isPeriodicCoerciveHamiltonian_of_radial hG hG_lim hW_cont hW_per
  have hH₁W : IsPeriodicCoerciveHamiltonian (fun y q => H₁ q - W y) :=
    isPeriodicCoerciveHamiltonian_of_radial hg_cont hg_lim hW_cont hW_per
  have hH_coerc' : IsPeriodicCoerciveHamiltonian (fun y q => (H q - W y) + a) := by
    simpa only [← hH_shift] using hH_coerc
  have hfV_coerc' : IsPeriodicCoerciveHamiltonian (fun y q => (H₁ q - W y) + a) := by
    simpa only [← hH₁_shift] using hfV_coerc
  have hadd_H := hHW.effectiveHamiltonian_add_const a hH_coerc' p
  have hadd_H₁ := hH₁W.effectiveHamiltonian_add_const a hfV_coerc' p
  have heq_H : effectiveHamiltonian hH_coerc p = effectiveHamiltonian hH_coerc' p :=
    effectiveHamiltonian_eq_of_isCellConstant hH_coerc p (by
      rw [hH_shift]
      exact isCellConstant_effectiveHamiltonian hH_coerc' p)
  have heq_H₁ : effectiveHamiltonian hfV_coerc p = effectiveHamiltonian hfV_coerc' p :=
    effectiveHamiltonian_eq_of_isCellConstant hfV_coerc p (by
      rw [hH₁_shift]
      exact isCellConstant_effectiveHamiltonian hfV_coerc' p)
  suffices hgoal : effectiveHamiltonian hHW p = max (effectiveHamiltonian hH₁W p) 0 by
    rw [heq_H, hadd_H, heq_H₁, hadd_H₁, hgoal, ← max_add_add_right]
    simp [a]
  have hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁ :=
    quasiconvexOn_radial_of_monoOn hg_mono.monotoneOn
  have hH₁_even : ∀ q, H₁ (-q) = H₁ q := fun q => by simp [H₁]
  have hH₁_out : ∀ q, R ≤ ‖q‖ → H₁ q = H q := fun q hq => by
    have : 0 ≤ g ‖q‖ := sub_nonneg.mpr (hg_mono.monotoneOn hR (hR.trans hq) hq |> fun h => by
      dsimp only [g] at h; linarith [sub_self (f R)])
    exact (max_eq_left this).symm
  have hH₁_in : ∀ q, ‖q‖ < R → H₁ q < 0 := fun q hq =>
    sub_neg.mpr (hf_mono (norm_nonneg q) hR hq)
  have h0_le : 0 ≤ effectiveHamiltonian hHW p := by
    simpa [hWy₀] using continuous_le_effectiveHamiltonian hHW (f := fun y => -W y)
      hW_cont.neg (fun y q => by linarith [le_max_right (g ‖q‖) 0]) p y₀
  have h1_le : effectiveHamiltonian hH₁W p ≤ effectiveHamiltonian hHW p :=
    effectiveHamiltonian_mono hH₁W hHW
      (fun y q => sub_le_sub_right (le_max_left _ _) _) p
  refine le_antisymm ?_ (max_le h1_le h0_le)
  rcases le_or_gt 0 (effectiveHamiltonian hH₁W p) with hpos | hneg
  · exact (radial_step2_quasiconvex hH₁_qconv hH₁_even hH₁_out hH₁_in hW_nn hHW hH₁W hpos).trans
      (le_max_left _ _)
  · suffices hle0 : effectiveHamiltonian hHW p ≤ 0 from hle0.trans (le_max_right _ _)
    rcases le_or_gt ‖p‖ R with hpR | hpR
    · have hgp : H p = 0 := by
        have hle := sub_nonpos.mpr (hf_mono.monotoneOn (norm_nonneg p) hR hpR)
        exact max_eq_right hle
      have hrb := (hHW.effectiveHamiltonian_rough_bounds p).2.trans
        (ciSup_le fun y => sub_le_self (H p) (hW_nn y))
      linarith
    · obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hW_cont hW_per).subset_closedBall (0 : ℝ)
      have hB_nn : 0 ≤ B := (norm_nonneg (W 0)).trans (by simpa using hB ⟨0, rfl⟩)
      have hWB : ∀ y, |W y| ≤ B := fun y => by
        have h1 := hB ⟨y, rfl⟩
        rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
      have hWsc : ∀ σ : ℝ, Continuous (fun y => σ * W y) ∧ IsPeriodic (fun y => σ * W y) :=
        fun σ => ⟨continuous_const.mul hW_cont, fun k y => by simp only [hW_per k y]⟩
      let hHσ : ∀ σ ≤ (1 : ℝ), IsPeriodicCoerciveHamiltonian (fun y q => H q - σ * W y) :=
        fun _ hσ1 => isPeriodicCoerciveHamiltonian_scale_sub_radial hHW hW_cont hW_per hW_nn hσ1
      let hH₁σ : ∀ σ ≤ (1 : ℝ), IsPeriodicCoerciveHamiltonian (fun y q => H₁ q - σ * W y) :=
        fun _ hσ1 => isPeriodicCoerciveHamiltonian_scale_sub_radial hH₁W hW_cont hW_per hW_nn hσ1
      let f₁ : ℝ → ℝ := fun σ => if h : σ ≤ 1 then effectiveHamiltonian (hH₁σ σ h) p else 0
      have hf₁_eq : ∀ (σ : ℝ) (hσ : σ ≤ 1), f₁ σ = effectiveHamiltonian (hH₁σ σ hσ) p :=
        fun σ hσ => by dsimp only [f₁]; split_ifs; rfl
      have hf₁_cont : ContinuousOn f₁ (Icc (0 : ℝ) 1) := by
        refine continuousOn_Icc_of_lip_radial hB_nn fun σ₁ hσ₁ σ₂ hσ₂ => ?_
        rw [hf₁_eq σ₁ hσ₁.2, hf₁_eq σ₂ hσ₂.2]
        refine abs_effectiveHamiltonian_sub_le (hH₁σ σ₁ hσ₁.2) (hH₁σ σ₂ hσ₂.2)
          (fun y q => ?_) p
        have heq : (H₁ q - σ₁ * W y) - (H₁ q - σ₂ * W y) = (σ₂ - σ₁) * W y := by ring
        rw [heq, abs_mul, abs_sub_comm σ₂ σ₁, mul_comm]
        exact mul_le_mul_of_nonneg_right (hWB y) (abs_nonneg _)
      have hf₁_zero : f₁ 0 = H₁ p := by
        rw [hf₁_eq 0 zero_le_one]
        have hrb := (hH₁σ 0 zero_le_one).effectiveHamiltonian_rough_bounds p
        exact eq_of_rough_const_radial
          ⟨by convert hrb.1 using 2; simp, by convert hrb.2 using 2; simp⟩
      have hf₁_one : f₁ 1 = effectiveHamiltonian hH₁W p := by
        rw [hf₁_eq 1 le_rfl]
        exact le_antisymm
          (effectiveHamiltonian_mono (hH₁σ 1 le_rfl) hH₁W (fun y q => by simp) p)
          (effectiveHamiltonian_mono hH₁W (hH₁σ 1 le_rfl) (fun y q => by simp) p)
      have hH₁p_pos : 0 < H₁ p := sub_pos.mpr (hf_mono hR (hR.trans hpR.le) hpR)
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf₁_cont
        ⟨hf₁_one ▸ hneg.le, hf₁_zero ▸ hH₁p_pos.le⟩
      rw [hf₁_eq s hs.2] at hfs
      have hs_le := radial_step2_quasiconvex hH₁_qconv hH₁_even hH₁_out hH₁_in
        (fun y => mul_nonneg hs.1 (hW_nn y)) (hHσ s hs.2) (hH₁σ s hs.2) (by linarith [hfs])
      have hmono := effectiveHamiltonian_mono hHW (hHσ s hs.2)
        (fun y q => by linarith [mul_le_of_le_one_left (hW_nn y) hs.2]) p
      linarith

end PDEBase.HamiltonJacobi

end
