/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonianComparison
import AnalysisBase.Convex.SupergradientOperations

/-!
# Representation Formulas for Nonconvex One-Well Hamiltonians

This file formalizes the one-well representation formulas from Section 4.6 (`chapter-periodic.tex`,
lines 1445–1813) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

* **Theorem 4.28** (`thm:rep1`, `chapter-periodic.tex`, statement lines 1493–1506, proof lines
  1513–1617): `H̄(p) = max{H̄₁(p), H̄₂(p), 0}` and `H̄` is even, for a one-well coercive
  Hamiltonian `H = max{H₁, H₂}` with `U` open bounded.
  *Note on a misprint:* condition `eq: H bar nonconvex simplest case 2` (`chapter-periodic.tex`,
  lines 1466–1473) prints `H₂ < 0` in `ℝⁿ \ U`, contradicting continuity and `H = 0` on `∂U`. We
  use `∀ p ∉ closure U, H₂ p < 0` (`TRAN-THM-4-28-CLOSURE`, row 35 of
  `paper_registry/misprints/Tran2021.md`). Connectedness of `U` is not needed and is omitted.
* **Corollary 4.30** (`cor:rep1`, `chapter-periodic.tex`, lines 1674–1687): radial case `ψ(|p|)`.
* **Corollary 4.33** (`cor:rep3`, `chapter-periodic.tex`, lines 1750–1813): when
  `osc V ≥ max_{Ū} H`, `H̄(p) = max{H̄₁(p), -min V}` and `H̄` is quasiconvex (omitting the unused
  `H₂` hypothesis, using the packet's gauge-modulus construction `H₂⁺`).
* **Corollary 4.32** (`cor:rep2`, `chapter-periodic.tex`, lines 1701–1719): radial case with
  truncated branch `H̃₁(p) = max{ψ₁(|p|), 0}` (misprints 11 and 12 of `Tran2021.md`).

## Main declarations

* `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_oneWell`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_oneWell`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_radial_oneWell`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_le_oscillation`
* `PDEBase.HamiltonJacobi.quasiconvexOn_effectiveHamiltonian_of_le_oscillation`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_large_oscillation`
* `PDEBase.HamiltonJacobi.quasiconvexOn_effectiveHamiltonian_of_large_oscillation`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_radial_truncated`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (frechetSubdiff_neg_iff)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Private helpers -/

private lemma quasiconvexOn_sub_const {n : ℕ} {f : E n → ℝ}
    (hf : QuasiconvexOn ℝ Set.univ f) (c : ℝ) :
    QuasiconvexOn ℝ Set.univ (fun p => f p - c) := by
  intro r a ha b hb s t hs ht hst
  refine ⟨Set.mem_univ _, ?_⟩
  have hm := (hf (r + c)) ⟨trivial, by linarith [ha.2]⟩ ⟨trivial, by linarith [hb.2]⟩ hs ht hst
  linarith [hm.2]

private lemma continuous_of_sub_periodic {n : ℕ} {K V : E n → ℝ}
    (hKV : IsPeriodicCoerciveHamiltonian (fun y q => K q - V y)) : Continuous K := by
  have h0 : Continuous fun q : E n => K q - V 0 :=
    hKV.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : Continuous fun q : E n => (K q - V 0) + V 0 := h0.add continuous_const
  have heq : (fun q => (K q - V 0) + V 0) = K := funext fun q => sub_add_cancel _ _
  rwa [heq] at h1

private lemma eq_of_rough_const {n : ℕ} {c₀ a : ℝ}
    (h : (⨅ _ : E n, a) ≤ c₀ ∧ c₀ ≤ ⨆ _ : E n, a) : c₀ = a := by
  rw [ciInf_const] at h; rw [ciSup_const] at h; exact le_antisymm h.2 h.1

private lemma isPeriodicCoerciveHamiltonian_scale_sub {n : ℕ} {K V : E n → ℝ}
    (hKV : IsPeriodicCoerciveHamiltonian (fun y q => K q - V y))
    (hV : Continuous V) (hVp : IsPeriodic V) (hVnn : ∀ y, 0 ≤ V y)
    {σ : ℝ} (hσ1 : σ ≤ 1) :
    IsPeriodicCoerciveHamiltonian (fun y q => K q - σ * V y) where
  continuous :=
    ((continuous_of_sub_periodic hKV).comp continuous_snd).sub
      (continuous_const.mul (hV.comp continuous_fst))
  periodic k y q := by simp only [hVp k y]
  coercive M := by
    obtain ⟨R, hR⟩ := hKV.coercive M
    exact ⟨R, fun y q hq => by
      linarith [hR y q hq, mul_le_of_le_one_left (hVnn y) hσ1]⟩

private lemma isPeriodicCoerciveHamiltonian_reflect_anti {n : ℕ} {K V : E n → ℝ}
    (hK_cont : Continuous K)
    (hK_lim : Filter.Tendsto K (Filter.cocompact (E n)) Filter.atBot)
    (hV_cont : Continuous V) (hV_per : IsPeriodic V) :
    IsPeriodicCoerciveHamiltonian (fun y q => -K (-q) + V y) where
  continuous := ((hK_cont.comp continuous_snd.neg).neg).add (hV_cont.comp continuous_fst)
  periodic k y q := by simp only [hV_per k y]
  coercive M := by
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV_cont hV_per).subset_closedBall (0 : ℝ)
    have hVB : ∀ y, -B ≤ V y := fun y =>
      (abs_le.mp (by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hB ⟨y, rfl⟩)).1
    have hlim : ∀ᶠ q in Bornology.cobounded (E n), K q ≤ -(M + B) := by
      rw [Metric.cobounded_eq_cocompact]; exact hK_lim.eventually_le_atBot (-(M + B))
    obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hlim
    exact ⟨R, fun y q hq => by linarith [hR (by simpa using hq : (-q) ∈ {x | R ≤ ‖x‖}), hVB y]⟩

private lemma quasiconvexOn_reflect_add {n : ℕ} {K : E n → ℝ}
    (hK_qconc : QuasiconcaveOn ℝ Set.univ K) (a : ℝ) :
    QuasiconvexOn ℝ Set.univ (fun q => -K (-q) + a) := by
  intro r x hx y hy s t hs ht hst
  refine ⟨Set.mem_univ _, ?_⟩
  have hmem := (hK_qconc (a - r)) ⟨trivial, by have := hx.2; dsimp only at this; linarith⟩
    ⟨trivial, by have := hy.2; dsimp only at this; linarith⟩ hs ht hst
  have hneg : -(s • x + t • y) = s • (-x) + t • (-y) := by module
  change -K (-(s • x + t • y)) + a ≤ r; rw [hneg]; linarith [hmem.2]

private lemma continuousOn_Icc_of_bound {f : ℝ → ℝ} {B : ℝ} (hB_nn : 0 ≤ B)
    (hlip : ∀ σ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ σ₂ ∈ Set.Icc (0 : ℝ) 1, |f σ₁ - f σ₂| ≤ B * |σ₁ - σ₂|) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro σ hσ ε hε
  refine ⟨ε / (B + 1), div_pos hε (by linarith), fun τ hτ hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f τ - f σ| ≤ B * |τ - σ| := hlip τ hτ σ hσ
    _ < (B + 1) * (ε / (B + 1)) := by
      by_cases h0 : τ - σ = 0
      · rw [h0, abs_zero, mul_zero, mul_div_cancel₀ _ (by linarith)]; exact hε
      · have hpos : 0 < |τ - σ| := abs_pos.mpr h0; nlinarith
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-! ### Theorem 4.28: the four steps and main formula -/

private lemma oneWell_step1 {n : ℕ} {H H₁ H₂ W : E n → ℝ}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hW : Continuous W) (hWnn : ∀ y, 0 ≤ W y) {y₀ : E n} (hy₀ : W y₀ = 0)
    (hHW : IsPeriodicCoerciveHamiltonian (fun y p => H p - W y))
    (hH₁W : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - W y))
    (p : E n) {c₂ : ℝ} (hc₂ : IsCellConstant (fun y q => H₂ q - W y) p c₂) :
    0 ≤ effectiveHamiltonian hHW p ∧ effectiveHamiltonian hHW p ≤ H p ∧
      effectiveHamiltonian hH₁W p ≤ effectiveHamiltonian hHW p ∧
      c₂ ≤ effectiveHamiltonian hHW p := by
  have h0 : 0 ≤ effectiveHamiltonian hHW p := by
    simpa [hy₀] using continuous_le_effectiveHamiltonian hHW (f := fun y => -W y)
      (hW.neg : Continuous fun y => -W y) (fun y q => by linarith [hH_nn q]) p y₀
  have hupp : effectiveHamiltonian hHW p ≤ H p :=
    (hHW.effectiveHamiltonian_rough_bounds p).2.trans
      (ciSup_le fun y => sub_le_self (H p) (hWnn y))
  have hm₁ := effectiveHamiltonian_mono hH₁W hHW
    (fun y q => by rw [hH_max q]; exact sub_le_sub_right (le_max_left _ _) _) p
  have hm₂ := isCellConstant_le_effectiveHamiltonian hHW
    (fun y q => by rw [hH_max q]; exact sub_le_sub_right (le_max_right _ _) _) hc₂
  exact ⟨h0, hupp, hm₁, hm₂⟩

private lemma oneWell_step2 {n : ℕ} {H H₁ W : E n → ℝ} {U : Set (E n)}
    (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁) (hH₁_even : ∀ p, H₁ (-p) = H₁ p)
    (hH₁_out : ∀ p ∉ U, H₁ p = H p) (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hWnn : ∀ y, 0 ≤ W y)
    (hHW : IsPeriodicCoerciveHamiltonian (fun y p => H p - W y))
    (hH₁W : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - W y))
    {p : E n} (hpos : 0 ≤ effectiveHamiltonian hH₁W p) :
    effectiveHamiltonian hHW p ≤ effectiveHamiltonian hH₁W p := by
  have heven := hH₁W.effectiveHamiltonian_neg_of_quasiconvex
    (fun y => quasiconvexOn_sub_const hH₁_qconv (W y)) (fun y q => by simp [hH₁_even]) p
  obtain ⟨c₁, v, L, hvL, hvP, -, hvSol⟩ := hH₁W.exists_lipschitz_cell_solution (-p)
  have hc₁ : effectiveHamiltonian hH₁W p = c₁ := heven.symm.trans
    (effectiveHamiltonian_eq_of_isCellConstant hH₁W (-p) ⟨v, hvL.continuous, hvP, hvSol⟩)
  rw [hc₁]
  refine (hHW.isLeast_effectiveHamiltonian p).2
    ⟨-v, hvL.continuous.neg, fun k y => by simp only [Pi.neg_apply, hvP k y], ?_⟩
  intro y _ q hq; rw [frechetSuperdiffWithin_univ] at hq
  have heq := hH₁W.eq_of_mem_frechetSubdiff_of_quasiconvex
    (fun z => quasiconvexOn_sub_const hH₁_qconv (W z)) hvL hvSol
    ((frechetSubdiff_neg_iff v y (-q)).mp (by simpa using hq))
  have harg : -p + -q = -(p + q) := by abel
  rw [harg, hH₁_even] at heq
  have hnotU : p + q ∉ U := fun hm => absurd (hH₁_in _ hm) (not_lt.mpr (by linarith [hWnn y]))
  change H (p + q) - W y - c₁ ≤ 0; rw [← hH₁_out _ hnotU]; linarith

private lemma oneWell_step3 {n : ℕ} {H H₂ W : E n → ℝ} {U : Set (E n)}
    (hH₂_cont : Continuous H₂) (hH₂_qconc : QuasiconcaveOn ℝ Set.univ H₂)
    (hH₂_in : ∀ p ∈ U, H₂ p = H p) (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Filter.Tendsto H₂ (Filter.cocompact (E n)) Filter.atBot)
    (hW : Continuous W) (hWp : IsPeriodic W) (hWnn : ∀ y, 0 ≤ W y)
    (hHW : IsPeriodicCoerciveHamiltonian (fun y p => H p - W y))
    {p : E n} {c₂ : ℝ} (hc₂ : IsCellConstant (fun y q => H₂ q - W y) p c₂)
    (hpos : 0 ≤ c₂) : effectiveHamiltonian hHW p ≤ c₂ := by
  obtain ⟨v, L, hvL, hvP, -, hvSol⟩ :=
    exists_lipschitz_cell_solution_of_antiCoercive hH₂_cont hH₂_lim hW hWp p hc₂
  let K' : E n → E n → ℝ := fun y q => -H₂ (-q) + W y
  have hK' := isPeriodicCoerciveHamiltonian_reflect_anti hH₂_cont hH₂_lim hW hWp
  have hv_neg_lip : LipschitzWith L (-v) := by
    rw [lipschitzWith_iff_dist_le_mul]
    exact fun a b => by simpa [Real.dist_eq, abs_sub_comm] using hvL.dist_le_mul a b
  have hv_neg_sol : IsCellSolution K' (-p) (-c₂) (-v) := by
    refine ⟨?_, ?_⟩ <;> intro y _ q hq
    · rw [frechetSuperdiffWithin_univ] at hq
      have hge := hvSol.2.nonneg trivial ((frechetSubdiff_neg_iff v y (-q)).mp (by simpa using hq))
      have harg : -(-p + q) = p + -q := by abel
      change K' y (-p + q) - -c₂ ≤ 0; dsimp only [K']; rw [harg]; linarith
    · rw [frechetSubdiffWithin_univ] at hq
      have hle := hvSol.1.le_zero trivial (by simpa using (frechetSubdiff_neg_iff (-v) y q).mpr hq)
      have harg : -(-p + q) = p + -q := by abel
      change 0 ≤ K' y (-p + q) - -c₂; dsimp only [K']; rw [harg]; linarith
  refine (hHW.isLeast_effectiveHamiltonian p).2 ⟨v, hvL.continuous, hvP, ?_⟩
  intro y _ q hq; rw [frechetSuperdiffWithin_univ] at hq
  have hq' : -q ∈ AnalysisBase.Convex.frechetSubdiff (-v) y := by
    simpa using (frechetSubdiff_neg_iff (-v) y (-q)).mp (by simpa [neg_neg] using hq)
  have heq := hK'.eq_of_mem_frechetSubdiff_of_quasiconvex
    (fun z => quasiconvexOn_reflect_add hH₂_qconc (W z)) hv_neg_lip hv_neg_sol hq'
  have harg : -p + -q = -(p + q) := by abel
  rw [harg, neg_neg] at heq
  have hmem : p + q ∈ closure U := by
    by_contra hnot; exact absurd (hH₂_out _ hnot) (not_lt.mpr (by linarith [hWnn y]))
  change H (p + q) - W y - c₂ ≤ 0
  rw [← (Set.EqOn.closure hH₂_in hH₂_cont (continuous_of_sub_periodic hHW)) hmem]; linarith

private lemma oneWell_step4 {n : ℕ} {H H₁ H₂ V : E n → ℝ} {U : Set (E n)}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_zero : {p | H p = 0} = frontier U)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p)) (hU_open : IsOpen U)
    (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁) (hH₁_even : ∀ p, H₁ (-p) = H₁ p)
    (hH₁_out : ∀ p ∉ U, H₁ p = H p) (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂) (hH₂_qconc : QuasiconcaveOn ℝ Set.univ H₂)
    (hH₂_in : ∀ p ∈ U, H₂ p = H p) (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Filter.Tendsto H₂ (Filter.cocompact (E n)) Filter.atBot)
    (hV : Continuous V) (hVp : IsPeriodic V)
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : E n} (hy₀ : V y₀ = 0)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))
    {p : E n} {c₂ : ℝ} (hc₂ : IsCellConstant (fun y q => H₂ q - V y) p c₂)
    (h1_neg : effectiveHamiltonian hH₁V p < 0) (hc₂_neg : c₂ < 0) :
    effectiveHamiltonian hHV p ≤ 0 := by
  have hupp := (oneWell_step1 hH_nn hH_max hV hVnn hy₀ hHV hH₁V p hc₂).2.1
  by_cases hp_fr : p ∈ frontier U
  · have h0 : H p = 0 := (Set.ext_iff.mp hH_zero p).mpr hp_fr; linarith
  obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV hVp).subset_closedBall (0 : ℝ)
  have hB_nn : 0 ≤ B := (norm_nonneg (V 0)).trans (by simpa using hB ⟨0, rfl⟩)
  have hVB : ∀ y, |V y| ≤ B := fun y => by
    have h1 := hB ⟨y, rfl⟩; rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
  let hHσ : ∀ σ ≤ (1 : ℝ), IsPeriodicCoerciveHamiltonian (fun y q => H q - σ * V y) :=
    fun _ hσ1 => isPeriodicCoerciveHamiltonian_scale_sub hHV hV hVp hVnn hσ1
  let hH₁σ : ∀ σ ≤ (1 : ℝ), IsPeriodicCoerciveHamiltonian (fun y q => H₁ q - σ * V y) :=
    fun _ hσ1 => isPeriodicCoerciveHamiltonian_scale_sub hH₁V hV hVp hVnn hσ1
  have hVsc : ∀ σ : ℝ, Continuous (fun y => σ * V y) ∧ IsPeriodic (fun y => σ * V y) :=
    fun σ => ⟨continuous_const.mul hV, fun k y => by simp only [hVp k y]⟩
  by_cases hp_cl : p ∈ closure U
  · have hp_in : p ∈ U := by
      by_contra hnot; exact hp_fr ⟨hp_cl, by rwa [hU_open.interior_eq]⟩
    have hc₂ex : ∀ σ : ℝ, ∃! c : ℝ, IsCellConstant (fun y q => H₂ q - σ * V y) p c :=
      fun σ => existsUnique_isCellConstant_of_antiCoercive hH₂_cont hH₂_lim
        (hVsc σ).1 (hVsc σ).2 p
    let f₂ : ℝ → ℝ := fun σ => (hc₂ex σ).exists.choose
    have hf₂_spec : ∀ σ, IsCellConstant (fun y q => H₂ q - σ * V y) p (f₂ σ) :=
      fun σ => (hc₂ex σ).exists.choose_spec
    have hf₂_cont : ContinuousOn f₂ (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_Icc_of_bound hB_nn fun σ₁ _ σ₂ _ => ?_
      refine abs_isCellConstant_sub_le_of_antiCoercive hH₂_cont hH₂_lim hH₂_cont hH₂_lim
        (hVsc σ₁).1 (hVsc σ₁).2 (hVsc σ₂).1 (hVsc σ₂).2
        (fun y q => ?_) (hf₂_spec σ₁) (hf₂_spec σ₂)
      have heq : (H₂ q - σ₁ * V y) - (H₂ q - σ₂ * V y) = (σ₂ - σ₁) * V y := by ring
      rw [heq, abs_mul, abs_sub_comm σ₂ σ₁, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVB y) (abs_nonneg _)
    have hf₂_zero : f₂ 0 = H₂ p := by
      have hrb := isCellConstant_rough_bounds (K := fun y q => H₂ q - 0 * V y) (p := p)
        (continuous_const.sub (hVsc 0).1) (fun _ _ => by simp only [zero_mul]) (hf₂_spec 0)
      exact eq_of_rough_const ⟨by convert hrb.1 using 2; simp, by convert hrb.2 using 2; simp⟩
    have hf₂_one : f₂ 1 = c₂ :=
      (hc₂ex 1).unique (hf₂_spec 1) (by simpa only [one_mul] using hc₂)
    have hH₂p_pos : 0 < H₂ p := by
      have hne : H p ≠ 0 := fun h0 => hp_fr ((Set.ext_iff.mp hH_zero p).mp h0)
      rw [hH₂_in p hp_in]; exact lt_of_le_of_ne (hH_nn p) hne.symm
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf₂_cont
      ⟨hf₂_one ▸ hc₂_neg.le, hf₂_zero ▸ hH₂p_pos.le⟩
    have hs_le := oneWell_step3 hH₂_cont hH₂_qconc hH₂_in hH₂_out hH₂_lim
      (hVsc s).1 (hVsc s).2 (fun y => mul_nonneg hs.1 (hVnn y)) (hHσ s hs.2)
      (hf₂_spec s) (by linarith [hfs])
    have hmono := effectiveHamiltonian_mono hHV (hHσ s hs.2)
      (fun y q => by linarith [mul_le_of_le_one_left (hVnn y) hs.2]) p
    linarith [hfs, hs_le, hmono]
  · have hp_notU : p ∉ U := fun h => hp_cl (subset_closure h)
    let f₁ : ℝ → ℝ := fun σ => if h : σ ≤ 1 then effectiveHamiltonian (hH₁σ σ h) p else 0
    have hf₁_eq : ∀ (σ : ℝ) (hσ : σ ≤ 1), f₁ σ = effectiveHamiltonian (hH₁σ σ hσ) p :=
      fun σ hσ => by dsimp only [f₁]; split_ifs; rfl
    have hf₁_cont : ContinuousOn f₁ (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_Icc_of_bound hB_nn fun σ₁ hσ₁ σ₂ hσ₂ => ?_
      rw [hf₁_eq σ₁ hσ₁.2, hf₁_eq σ₂ hσ₂.2]
      refine abs_effectiveHamiltonian_sub_le (hH₁σ σ₁ hσ₁.2) (hH₁σ σ₂ hσ₂.2) (fun y q => ?_) p
      have heq : (H₁ q - σ₁ * V y) - (H₁ q - σ₂ * V y) = (σ₂ - σ₁) * V y := by ring
      rw [heq, abs_mul, abs_sub_comm σ₂ σ₁, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVB y) (abs_nonneg _)
    have hf₁_zero : f₁ 0 = H₁ p := by
      rw [hf₁_eq 0 zero_le_one]
      have hrb := (hH₁σ 0 zero_le_one).effectiveHamiltonian_rough_bounds p
      exact eq_of_rough_const ⟨by convert hrb.1 using 2; simp, by convert hrb.2 using 2; simp⟩
    have hf₁_one : f₁ 1 = effectiveHamiltonian hH₁V p := by
      rw [hf₁_eq 1 le_rfl]
      exact le_antisymm
        (effectiveHamiltonian_mono (hH₁σ 1 le_rfl) hH₁V (fun y q => by simp) p)
        (effectiveHamiltonian_mono hH₁V (hH₁σ 1 le_rfl) (fun y q => by simp) p)
    have hH₁p_pos : 0 < H₁ p := by
      have hne : H p ≠ 0 := fun h0 => hp_fr ((Set.ext_iff.mp hH_zero p).mp h0)
      rw [hH₁_out p hp_notU]; exact lt_of_le_of_ne (hH_nn p) hne.symm
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf₁_cont
      ⟨hf₁_one ▸ h1_neg.le, hf₁_zero ▸ hH₁p_pos.le⟩
    rw [hf₁_eq s hs.2] at hfs
    have hs_le := oneWell_step2 hH₁_qconv hH₁_even hH₁_out hH₁_in
      (fun y => mul_nonneg hs.1 (hVnn y)) (hHσ s hs.2) (hH₁σ s hs.2) (by linarith [hfs])
    have hmono := effectiveHamiltonian_mono hHV (hHσ s hs.2)
      (fun y q => by linarith [mul_le_of_le_one_left (hVnn y) hs.2]) p
    linarith [hfs, hs_le, hmono]

/-- **Theorem 4.28** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label `thm:rep1`,
`chapter-periodic.tex`, statement lines 1493–1506, proof lines 1513–1617):
for a coercive separable Hamiltonian `H(p) - V(y)` with `H = max{H₁, H₂}` satisfying the one-well
structure `eq: H bar nonconvex simplest case 1`–`2` (`chapter-periodic.tex`, lines 1453–1473) and
`min V = 0`, `H̄(p) = max{H̄₁(p), H̄₂(p), 0}` for every `p ∈ ℝⁿ`.

*Misprint note:* condition `eq: H bar nonconvex simplest case 2` (`chapter-periodic.tex`, lines
1466–1473) prints `H₂ < 0` in `ℝⁿ \ U`, which contradicts continuity of `H₂` and `H = 0` on
`∂U` (finding `TRAN-THM-4-28-CLOSURE`, row 35 of `paper_registry/misprints/Tran2021.md`). We use
`hH₂_out : ∀ p ∉ closure U, H₂ p < 0`. Connectedness of `U` is not needed and is omitted. -/
theorem effectiveHamiltonian_eq_max_of_oneWell {n : ℕ}
    {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂) (hH₂_qconc : QuasiconcaveOn ℝ Set.univ H₂)
    (hH₂_even : ∀ p, H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
    (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Filter.Tendsto H₂ (Filter.cocompact _) Filter.atBot)
    (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V)
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))
    (p : EuclideanSpace ℝ (Fin n)) {c₂ : ℝ}
    (hc₂ : IsCellConstant (fun y q => H₂ q - V y) p c₂) :
    effectiveHamiltonian hHV p = max (max (effectiveHamiltonian hH₁V p) c₂) 0 := by
  let _ := hH_min; let _ := hU_bdd; let _ := hH_even; let _ := hH₁_cont; let _ := hH₂_even
  have h1 := oneWell_step1 hH_nn hH_max hV hVnn hy₀ hHV hH₁V p hc₂
  have h_ge : max (max (effectiveHamiltonian hH₁V p) c₂) 0 ≤ effectiveHamiltonian hHV p :=
    max_le (max_le h1.2.2.1 h1.2.2.2) h1.1
  have h_le : effectiveHamiltonian hHV p ≤ max (max (effectiveHamiltonian hH₁V p) c₂) 0 := by
    rcases le_or_gt 0 (effectiveHamiltonian hH₁V p) with h1p | h1n
    · exact (oneWell_step2 hH₁_qconv hH₁_even hH₁_out hH₁_in hVnn hHV hH₁V h1p).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · rcases le_or_gt 0 c₂ with h2p | h2n
      · exact (oneWell_step3 hH₂_cont hH₂_qconc hH₂_in hH₂_out hH₂_lim hV hVp hVnn
          hHV hc₂ h2p).trans ((le_max_right _ _).trans (le_max_left _ _))
      · refine (oneWell_step4 hH_nn hH_zero hH_max hU_open hH₁_qconv hH₁_even hH₁_out hH₁_in
          hH₂_cont hH₂_qconc hH₂_in hH₂_out hH₂_lim hV hVp hVnn hy₀ hHV hH₁V hc₂ h1n h2n).trans
          (le_max_right _ _)
  exact le_antisymm h_le h_ge

/-- **Theorem 4.28, evenness** (Tran, `thm:rep1`, `chapter-periodic.tex`, line 1506 and
lines 1615–1617): under the one-well hypotheses of Theorem 4.28 (with corrected `hH₂_out`, finding
`TRAN-THM-4-28-CLOSURE`, row 35 of `paper_registry/misprints/Tran2021.md`), `H̄` is even. -/
theorem effectiveHamiltonian_neg_of_oneWell {n : ℕ}
    {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂) (hH₂_qconc : QuasiconcaveOn ℝ Set.univ H₂)
    (hH₂_even : ∀ p, H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
    (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Filter.Tendsto H₂ (Filter.cocompact _) Filter.atBot)
    (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V)
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y)) :
    ∀ p, effectiveHamiltonian hHV (-p) = effectiveHamiltonian hHV p := by
  intro p
  obtain ⟨c₂, hc₂, -⟩ := existsUnique_isCellConstant_of_antiCoercive hH₂_cont hH₂_lim hV hVp p
  have hc₂_neg := isCellConstant_neg_of_quasiconcave_even hH₂_cont hH₂_qconc hH₂_even hH₂_lim
    hV hVp hc₂
  have h1_neg := hH₁V.effectiveHamiltonian_neg_of_quasiconvex
    (fun y => quasiconvexOn_sub_const hH₁_qconv (V y)) (fun y q => by simp [hH₁_even]) p
  rw [effectiveHamiltonian_eq_max_of_oneWell hH_nn hH_min hU_open hU_bdd hH_zero hH_even hH_max
      hH₁_cont hH₁_qconv hH₁_even hH₁_out hH₁_in hH₂_cont hH₂_qconc hH₂_even hH₂_in hH₂_out
      hH₂_lim hV hVp hVnn hy₀ hHV hH₁V (-p) hc₂_neg,
    effectiveHamiltonian_eq_max_of_oneWell hH_nn hH_min hU_open hU_bdd hH_zero hH_even hH_max
      hH₁_cont hH₁_qconv hH₁_even hH₁_out hH₁_in hH₂_cont hH₂_qconc hH₂_even hH₂_in hH₂_out
      hH₂_lim hV hVp hVnn hy₀ hHV hH₁V p hc₂, h1_neg]

/-! ### Corollary 4.30: radial one-well Hamiltonians -/

private lemma strictMonoOn_psi1_Ici {ψ ψ₁ : ℝ → ℝ}
    (hψ_mono : StrictMonoOn ψ (Set.Ici 1)) (hψ₁_eq : Set.EqOn ψ₁ ψ (Set.Ici 1))
    (hψ₁_mono : StrictMonoOn ψ₁ (Set.Icc 0 1)) : StrictMonoOn ψ₁ (Set.Ici 0) := by
  intro a ha b hb hab
  rcases le_or_gt a 1 with ha1 | ha1 <;> rcases le_or_gt b 1 with hb1 | hb1
  · exact hψ₁_mono ⟨ha, ha1⟩ ⟨hb, hb1⟩ hab
  · have ha_le := hψ₁_mono.monotoneOn ⟨ha, ha1⟩ ⟨zero_le_one, le_rfl⟩ ha1
    have h1b := hψ_mono (by simp) hb1.le hb1
    rw [← hψ₁_eq (by simp : (1 : ℝ) ∈ Set.Ici 1), ← hψ₁_eq hb1.le] at h1b
    exact ha_le.trans_lt h1b
  · exfalso; linarith
  · rw [hψ₁_eq ha1.le, hψ₁_eq hb1.le]; exact hψ_mono ha1.le hb1.le hab

private lemma strictAntiOn_psi2_Ici {ψ ψ₂ : ℝ → ℝ}
    (hψ_anti : StrictAntiOn ψ (Set.Icc 0 1)) (hψ₂_eq : Set.EqOn ψ₂ ψ (Set.Icc 0 1))
    (hψ₂_anti : StrictAntiOn ψ₂ (Set.Ici 1)) : StrictAntiOn ψ₂ (Set.Ici 0) := by
  intro a ha b hb hab
  rcases le_or_gt a 1 with ha1 | ha1 <;> rcases le_or_gt b 1 with hb1 | hb1
  · rw [hψ₂_eq ⟨ha, ha1⟩, hψ₂_eq ⟨hb, hb1⟩]; exact hψ_anti ⟨ha, ha1⟩ ⟨hb, hb1⟩ hab
  · have ha_ge : ψ₂ 1 ≤ ψ₂ a := by
      rw [hψ₂_eq ⟨ha, ha1⟩, hψ₂_eq ⟨zero_le_one, le_rfl⟩]
      exact hψ_anti.antitoneOn ⟨ha, ha1⟩ ⟨zero_le_one, le_rfl⟩ ha1
    exact (hψ₂_anti (by simp) hb1.le hb1).trans_le ha_ge
  · exfalso; linarith
  · exact hψ₂_anti ha1.le hb1.le hab

private lemma norm_comb_le_max {n : ℕ} {p q : E n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ‖a • p + b • q‖ ≤ max ‖p‖ ‖q‖ := by
  calc ‖a • p + b • q‖ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
    _ = a * ‖p‖ + b * ‖q‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * max ‖p‖ ‖q‖ + b * max ‖p‖ ‖q‖ := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max ‖p‖ ‖q‖ := by rw [← add_mul, hab, one_mul]

private lemma continuous_radial_of_continuousOn {n : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) : Continuous (fun p : E n => f ‖p‖) :=
  continuousOn_univ.mp (hf.comp continuous_norm.continuousOn fun _ _ => norm_nonneg _)

/-- **Corollary 4.30** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
label `cor:rep1`, `chapter-periodic.tex`, lines 1674–1687; radial conditions `psi-con` and
`psi-1-2` at lines 1637–1652):
if `H(p) = ψ(|p|)`, `H₁(p) = ψ₁(|p|)`, `H₂(p) = ψ₂(|p|)` satisfy the radial one-well assumptions
and `V` is continuous, periodic with `min V = 0`, then `H̄(p) = max{H̄₁(p), H̄₂(p), 0}`.
Closed intervals `[0, 1]` and `[1, ∞)` replace the book's open `(0, 1)` and `(1, ∞)` (equivalent
by continuity on `[0, ∞)`), and the `n = 0` case holds via rough bounds
(`TRAN-THM-4-28-CLOSURE` applies in the `n > 0` reduction to Theorem 4.28). -/
theorem effectiveHamiltonian_eq_max_of_radial_oneWell {n : ℕ}
    {ψ ψ₁ ψ₂ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_zero_pos : 0 < ψ 0) (hψ_one : ψ 1 = 0)
    (hψ_lim : Filter.Tendsto ψ Filter.atTop Filter.atTop)
    (hψ_anti : StrictAntiOn ψ (Set.Icc 0 1)) (hψ_mono : StrictMonoOn ψ (Set.Ici 1))
    (hψ₁_cont : ContinuousOn ψ₁ (Set.Ici 0))
    (hψ₁_eq : Set.EqOn ψ₁ ψ (Set.Ici 1)) (hψ₁_mono : StrictMonoOn ψ₁ (Set.Icc 0 1))
    (hψ₂_cont : ContinuousOn ψ₂ (Set.Ici 0))
    (hψ₂_eq : Set.EqOn ψ₂ ψ (Set.Icc 0 1)) (hψ₂_anti : StrictAntiOn ψ₂ (Set.Ici 1))
    (hψ₂_lim : Filter.Tendsto ψ₂ Filter.atTop Filter.atBot)
    (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V)
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => ψ ‖p‖ - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => ψ₁ ‖p‖ - V y))
    (p : EuclideanSpace ℝ (Fin n)) {c₂ : ℝ}
    (hc₂ : IsCellConstant (fun y q => ψ₂ ‖q‖ - V y) p c₂) :
    effectiveHamiltonian hHV p = max (max (effectiveHamiltonian hH₁V p) c₂) 0 := by
  let _ := hψ_cont; let _ := hψ_lim
  by_cases hn : n = 0
  · subst hn
    have hp0 : ‖p‖ = 0 := by rw [Subsingleton.elim p 0, norm_zero]
    have hV0 : ∀ y : E 0, V y = 0 := fun y => by rw [Subsingleton.elim y y₀, hy₀]
    have hrb := hHV.effectiveHamiltonian_rough_bounds p
    have hrb1 := hH₁V.effectiveHamiltonian_rough_bounds p
    have hrb2 := isCellConstant_rough_bounds (K := fun y q => ψ₂ ‖q‖ - V y) (p := p)
      (continuous_const.sub hV) (fun k y => by simp only [hVp k y]) hc₂
    have hH_eq : effectiveHamiltonian hHV p = ψ 0 :=
      eq_of_rough_const ⟨by convert hrb.1 using 2; simp [hp0, hV0],
        by convert hrb.2 using 2; simp [hp0, hV0]⟩
    have hH₁_eq : effectiveHamiltonian hH₁V p = ψ₁ 0 :=
      eq_of_rough_const ⟨by convert hrb1.1 using 2; simp [hp0, hV0],
        by convert hrb1.2 using 2; simp [hp0, hV0]⟩
    have hc₂_eq : c₂ = ψ₂ 0 :=
      eq_of_rough_const ⟨by convert hrb2.1 using 2; simp [hp0, hV0],
        by convert hrb2.2 using 2; simp [hp0, hV0]⟩
    have h20 : ψ₂ 0 = ψ 0 := hψ₂_eq ⟨le_rfl, zero_le_one⟩
    have h10 : ψ₁ 0 < 0 := by
      have h := hψ₁_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
      rwa [hψ₁_eq (by simp : (1 : ℝ) ∈ Set.Ici 1), hψ_one] at h
    rw [hH_eq, hH₁_eq, hc₂_eq, h20, max_eq_right (h10.le.trans hψ_zero_pos.le),
      max_eq_left hψ_zero_pos.le]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have : Nontrivial (E n) := ⟨⟨EuclideanSpace.single ⟨0, hnpos⟩ 1, 0, fun h => by
      have h0 := congrArg (fun x : E n => x ⟨0, hnpos⟩) h; simp at h0⟩⟩
    have hψ_nn : ∀ r ≥ 0, 0 ≤ ψ r := fun r hr => by
      rcases le_or_gt r 1 with hr1 | hr1
      · simpa [hψ_one] using hψ_anti.antitoneOn ⟨hr, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1
      · simpa [hψ_one] using hψ_mono.monotoneOn (by simp) hr1.le hr1.le
    have hψ_zero_iff : ∀ r ≥ 0, ψ r = 0 ↔ r = 1 := fun r hr => by
      refine ⟨fun h => ?_, fun h => by rw [h, hψ_one]⟩
      rcases lt_trichotomy r 1 with hr1 | rfl | hr1
      · exact absurd h (hψ_one ▸ (hψ_anti ⟨hr, hr1.le⟩ ⟨zero_le_one, le_rfl⟩ hr1).ne')
      · rfl
      · exact absurd h (hψ_one ▸ (hψ_mono (by simp) hr1.le hr1).ne')
    have hψ₁_smono := strictMonoOn_psi1_Ici hψ_mono hψ₁_eq hψ₁_mono
    have hψ₂_santi := strictAntiOn_psi2_Ici hψ_anti hψ₂_eq hψ₂_anti
    have hqconv₁ : QuasiconvexOn ℝ Set.univ (fun q : E n => ψ₁ ‖q‖) := by
      rw [quasiconvexOn_iff_le_max]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have hn := norm_comb_le_max (p := x) (q := y) ha hb hab
      rcases le_total ‖x‖ ‖y‖ with h | h <;> simp only [max_eq_right, max_eq_left, h] at hn
      exacts [(hψ₁_smono.monotoneOn (norm_nonneg _) (norm_nonneg _) hn).trans (le_max_right _ _),
        (hψ₁_smono.monotoneOn (norm_nonneg _) (norm_nonneg _) hn).trans (le_max_left _ _)]
    have hqconc₂ : QuasiconcaveOn ℝ Set.univ (fun q : E n => ψ₂ ‖q‖) := by
      rw [quasiconcaveOn_iff_min_le]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have hn := norm_comb_le_max (p := x) (q := y) ha hb hab
      rcases le_total ‖x‖ ‖y‖ with h | h <;> simp only [max_eq_right, max_eq_left, h] at hn
      exacts [(min_le_right _ _).trans (hψ₂_santi.antitoneOn (norm_nonneg _) (norm_nonneg _) hn),
        (min_le_left _ _).trans (hψ₂_santi.antitoneOn (norm_nonneg _) (norm_nonneg _) hn)]
    let U : Set (E n) := Metric.ball (0 : E n) 1
    let e₀ : E n := EuclideanSpace.single ⟨0, hnpos⟩ 1
    refine effectiveHamiltonian_eq_max_of_oneWell (U := U)
      (fun q => hψ_nn ‖q‖ (norm_nonneg q)) ⟨e₀, by simp [e₀, hψ_one]⟩
      Metric.isOpen_ball Metric.isBounded_ball ?_ (fun q => by simp [norm_neg]) ?_
      (continuous_radial_of_continuousOn hψ₁_cont) hqconv₁ (fun q => by simp [norm_neg]) ?_ ?_
      (continuous_radial_of_continuousOn hψ₂_cont) hqconc₂ (fun q => by simp [norm_neg]) ?_ ?_
      (hψ₂_lim.comp tendsto_norm_cocompact_atTop) hV hVp hVnn hy₀ hHV hH₁V p hc₂
    · rw [frontier_ball 0 one_ne_zero]; ext q; simp [hψ_zero_iff ‖q‖ (norm_nonneg q)]
    · intro q
      rcases le_or_gt ‖q‖ 1 with hq | hq
      · have h1 := hψ₁_mono.monotoneOn ⟨norm_nonneg q, hq⟩ ⟨zero_le_one, le_rfl⟩ hq
        rw [hψ₁_eq (by simp : (1 : ℝ) ∈ Set.Ici 1), hψ_one] at h1
        rw [hψ₂_eq ⟨norm_nonneg q, hq⟩, max_eq_right (h1.trans (hψ_nn ‖q‖ (norm_nonneg q)))]
      · have h2 := hψ₂_anti.antitoneOn (by simp) hq.le hq.le
        rw [hψ₂_eq ⟨zero_le_one, le_rfl⟩, hψ_one] at h2
        rw [hψ₁_eq hq.le, max_eq_left (h2.trans (hψ_nn ‖q‖ (norm_nonneg q)))]
    · intro q hq; rw [Metric.mem_ball, dist_zero_right, not_lt] at hq; exact hψ₁_eq hq
    · intro q hq; rw [Metric.mem_ball, dist_zero_right] at hq
      have h := hψ₁_mono ⟨norm_nonneg q, hq.le⟩ ⟨zero_le_one, le_rfl⟩ hq
      rwa [hψ₁_eq (by simp : (1 : ℝ) ∈ Set.Ici 1), hψ_one] at h
    · intro q hq; rw [Metric.mem_ball, dist_zero_right] at hq; exact hψ₂_eq ⟨norm_nonneg q, hq.le⟩
    · intro q hq
      rw [closure_ball 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right, not_le] at hq
      have h := hψ₂_anti (by simp : (1 : ℝ) ∈ Set.Ici 1) hq.le hq
      rwa [hψ₂_eq ⟨zero_le_one, le_rfl⟩, hψ_one] at h

/-! ### Corollary 4.33: large oscillation of `V` -/

private lemma isOpen_gauge_props {n : ℕ} {H H₁ : E n → ℝ} {U : Set (E n)}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hH_zero : {p | H p = 0} = frontier U)
    (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁) (hH₁_even : ∀ p, H₁ (-p) = H₁ p)
    (hH₁_out : ∀ p ∉ U, H₁ p = H p) (hH₁_in : ∀ p ∈ U, H₁ p < 0) :
    Convex ℝ U ∧ U ∈ 𝓝 (0 : E n) ∧ (∀ p ∈ U, -p ∈ U) ∧
      ∃ R > 0, ∀ p, ‖p‖ / R ≤ gauge U p := by
  have hU_eq : U = {p | H₁ p < 0} := Set.ext fun p => ⟨hH₁_in p, fun hp => by
    change H₁ p < 0 at hp; by_contra hnot; linarith [hH₁_out p hnot, hH_nn p]⟩
  have hU_conv : Convex ℝ U := by
    rw [hU_eq]; intro x hx y hy a b ha hb hab
    exact ((quasiconvexOn_iff_le_max.mp hH₁_qconv).2 (mem_univ x) (mem_univ y) ha hb hab).trans_lt
      (max_lt hx hy)
  have hU_symm : ∀ p ∈ U, -p ∈ U := fun p hp => by
    rw [hU_eq] at hp ⊢; change H₁ (-p) < 0; rwa [hH₁_even]
  have h0_mem : (0 : E n) ∈ U := by
    obtain ⟨p₀, hp₀⟩ := hH_min
    have hU_ne : U.Nonempty := by
      by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hfr : p₀ ∈ frontier U := hH_zero ▸ hp₀
      simp [h_empty] at hfr
    obtain ⟨q, hq⟩ := hU_ne
    simpa [smul_neg] using hU_conv hq (hU_symm q hq)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hU_nhds : U ∈ 𝓝 (0 : E n) := hU_open.mem_nhds h0_mem
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall (0 : E n)
  exact ⟨hU_conv, hU_nhds, hU_symm, max R₀ 1, by positivity, fun p => le_gauge_of_subset_closedBall
    (absorbent_nhds_zero hU_nhds) (by positivity)
    (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)))⟩

private lemma exists_large_osc_majorant {n : ℕ} {H : E n → ℝ} {U : Set (E n)}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0) (hH_cont : Continuous H)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hH_zero : {p | H p = 0} = frontier U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E n)) (hU_symm : ∀ p ∈ U, -p ∈ U)
    (hR : ∃ R > 0, ∀ p, ‖p‖ / R ≤ gauge U p) :
    ∃ H2p : E n → ℝ,
      Continuous H2p ∧ QuasiconcaveOn ℝ Set.univ H2p ∧ (∀ p, H2p (-p) = H2p p) ∧
      (∀ p ∈ U, H p ≤ H2p p) ∧ (∀ p ∈ frontier U, H2p p = 0) ∧
      (∀ p ∉ closure U, H2p p < 0) ∧
      Filter.Tendsto H2p (Filter.cocompact (E n)) Filter.atBot ∧
      ∀ p, H2p p ≤ sSup (H '' closure U) := by
  let g := gauge U
  have hg_cont : Continuous g := continuous_gauge hU_conv hU_nhds
  have hg_lt : ∀ p, g p < 1 ↔ p ∈ U := fun p => by
    simpa [hU_open.interior_eq] using gauge_lt_one_iff_mem_interior hU_conv hU_nhds (x := p)
  have hg_le : ∀ p, g p ≤ 1 ↔ p ∈ closure U :=
    fun p => gauge_le_one_iff_mem_closure hU_conv hU_nhds (x := p)
  have hg_eq : ∀ p, g p = 1 ↔ p ∈ frontier U :=
    fun p => gauge_eq_one_iff_mem_frontier hU_conv hU_nhds (x := p)
  have h1g_qconc : QuasiconcaveOn ℝ Set.univ (fun p => 1 - g p) := by
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hsub := gauge_add_le hU_conv (absorbent_nhds_zero hU_nhds) (a • x) (b • y)
    rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul] at hsub
    have hmax : a * g x + b * g y ≤ max (g x) (g y) := by
      calc a * g x + b * g y ≤ a * max (g x) (g y) + b * max (g x) (g y) := by
            gcongr; exacts [le_max_left _ _, le_max_right _ _]
        _ = max (g x) (g y) := by rw [← add_mul, hab, one_mul]
    have hmin_eq : min (1 - g x) (1 - g y) = 1 - max (g x) (g y) := by
      rcases le_total (g x) (g y) with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]
      · rw [max_eq_left h, min_eq_left (by linarith)]
    change min (1 - g x) (1 - g y) ≤ 1 - g (a • x + b • y)
    rw [hmin_eq]; linarith [hsub.trans hmax]
  obtain ⟨p₀, hp₀_zero⟩ := hH_min
  have hp₀_fr : p₀ ∈ frontier U := hH_zero ▸ hp₀_zero
  have hp₀_cl : p₀ ∈ closure U := frontier_subset_closure hp₀_fr
  have hp₀_g : g p₀ = 1 := (hg_eq p₀).mpr hp₀_fr
  have hcl_cpt : IsCompact (closure U) := hU_bdd.isCompact_closure
  let M : ℝ := sSup (H '' closure U)
  have hH_cl_bdd : BddAbove (H '' closure U) := (hcl_cpt.image hH_cont).isBounded.bddAbove
  have hH_le_M : ∀ p ∈ closure U, H p ≤ M :=
    fun p hp => le_csSup hH_cl_bdd (Set.mem_image_of_mem H hp)
  have hM_nn : 0 ≤ M := (hH_nn p₀).trans (hH_le_M p₀ hp₀_cl)
  let A : ℝ → Set (E n) := fun s => {q ∈ closure U | 1 - g q ≤ s}
  have hA_ne : ∀ s ≥ 0, (H '' A s).Nonempty :=
    fun s _ => ⟨H p₀, p₀, ⟨hp₀_cl, by linarith [hp₀_g]⟩, rfl⟩
  have hA_bdd : ∀ s, BddAbove (H '' A s) := fun s => hH_cl_bdd.mono (image_mono fun _ h => h.1)
  let ω : ℝ → ℝ := fun s => sSup (H '' A s)
  have hω_zero : ω 0 = 0 := le_antisymm (csSup_le (hA_ne 0 le_rfl) fun _ ⟨q, ⟨hcl, hqg⟩, hqe⟩ =>
    hqe ▸ ((Set.ext_iff.mp hH_zero q).mpr ((hg_eq q).mp (le_antisymm ((hg_le q).mpr hcl)
      (by linarith)))).le) (le_csSup (hA_bdd 0) ⟨p₀, ⟨hp₀_cl, by linarith [hp₀_g]⟩, hp₀_zero⟩)
  have hω_nn : ∀ s ≥ 0, 0 ≤ ω s := fun s _ =>
    (hH_nn p₀).trans (le_csSup (hA_bdd s) ⟨p₀, ⟨hp₀_cl, by linarith [hp₀_g]⟩, rfl⟩)
  have hω_le_M : ∀ s ≥ 0, ω s ≤ M := fun s hs =>
    csSup_le (hA_ne s hs) (by rintro _ ⟨q, hq, rfl⟩; exact hH_le_M q hq.1)
  have hω_mono : MonotoneOn ω (Set.Ici 0) := fun s hs _ _ hst =>
    csSup_le_csSup (hA_bdd _) (hA_ne s hs) (image_mono fun _ ⟨h1, h2⟩ => ⟨h1, h2.trans hst⟩)
  have hω_small : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 ≤ s → s ≤ δ → ω s ≤ ε := by
    intro ε hε
    let Kε : Set (E n) := {q ∈ closure U | ε / 2 ≤ H q}
    by_cases hKne : Kε.Nonempty
    · have hK_cpt : IsCompact Kε := hcl_cpt.of_isClosed_subset
        (isClosed_closure.inter (isClosed_le continuous_const hH_cont)) (fun _ h => h.1)
      obtain ⟨qmin, hqmin_mem, hqmin_min⟩ :=
        hK_cpt.exists_isMinOn hKne (continuous_const.sub hg_cont).continuousOn
      have hq_not_fr : qmin ∉ frontier U := fun hfr =>
        ((half_pos hε).trans_le hqmin_mem.2).ne' ((Set.ext_iff.mp hH_zero qmin).mpr hfr)
      have hq_in : qmin ∈ U := by
        by_contra hnot; exact hq_not_fr ⟨hqmin_mem.1, by rwa [hU_open.interior_eq]⟩
      have hq_gpos : 0 < 1 - g qmin := sub_pos.mpr ((hg_lt qmin).mpr hq_in)
      refine ⟨(1 - g qmin) / 2, half_pos hq_gpos, fun s hs hsδ => csSup_le (hA_ne s hs) ?_⟩
      rintro _ ⟨q, ⟨hq_cl, hqs⟩, rfl⟩
      have hq_not_K : q ∉ Kε := fun hK => by
        have hmin := isMinOn_iff.mp hqmin_min q hK
        change 1 - g qmin ≤ 1 - g q at hmin
        linarith [hq_gpos]
      have hHq : H q < ε / 2 := by by_contra hge; exact hq_not_K ⟨hq_cl, not_lt.mp hge⟩
      linarith
    · refine ⟨1, zero_lt_one, fun s hs _ => csSup_le (hA_ne s hs) ?_⟩
      rintro _ ⟨q, ⟨hq_cl, -⟩, rfl⟩
      have hHq : H q < ε / 2 := by by_contra hge; exact hKne ⟨q, hq_cl, not_lt.mp hge⟩
      linarith
  let ω_ext : ℝ → ℝ := fun u => ω (min (max u 0) 1)
  have hω_ext_mono : Monotone ω_ext := fun _ _ hu =>
    hω_mono (Set.mem_Ici.mpr (le_min (le_max_right _ _) zero_le_one))
      (Set.mem_Ici.mpr (le_min (le_max_right _ _) zero_le_one))
      (min_le_min (max_le_max hu le_rfl) le_rfl)
  let ω_hat : ℝ → ℝ := fun s => ∫ t in (1 : ℝ)..2, ω_ext (s * t)
  have hω_hat_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun t => ω_ext (s * t)) volume 1 2 :=
    fun s hs => Monotone.intervalIntegrable fun _ _ ht =>
      hω_ext_mono (mul_le_mul_of_nonneg_left ht hs)
  have hω_hat_nn : ∀ s, 0 ≤ s → 0 ≤ ω_hat s := fun s _ =>
    intervalIntegral.integral_nonneg (by norm_num)
      fun t _ => hω_nn _ (le_min (le_max_right _ _) zero_le_one)
  let φ : ℝ → ℝ := fun s => if s ≤ 0 then s else ω_hat s
  have hφ_mono : Monotone φ := fun s₁ s₂ hs => by
    dsimp only [φ]; split_ifs with h1 h2 h2
    · exact hs
    · exact h1.trans (hω_hat_nn s₂ (not_le.mp h2).le)
    · exfalso; linarith
    · exact intervalIntegral.integral_mono_on (by norm_num) (hω_hat_int s₁ (not_le.mp h1).le)
        (hω_hat_int s₂ (not_le.mp h2).le)
        fun t ht => hω_ext_mono (mul_le_mul_of_nonneg_right hs (by linarith [ht.1]))
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · exact continuousAt_id.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio 0, Iio_mem_nhds hs_neg, fun t ht => by
          dsimp only [φ]; simp only [ht.out.le, ↓reduceIte]; rfl⟩)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hω_small (ε / 2) (half_pos hε)
      refine ⟨min ε (δ / 2), lt_min hε (half_pos hδ_pos), fun t ht => ?_⟩
      rw [Real.dist_eq] at ht ⊢; rw [sub_zero] at ht
      have hφ0 : φ 0 = 0 := by simp [φ]
      rw [hφ0, sub_zero]
      dsimp only [φ]; split_ifs with ht0
      · exact ht.trans_le (min_le_left _ _)
      · have ht_pos : 0 ≤ t := (not_le.mp ht0).le
        have hle_top : ω_hat t ≤ ω (min (2 * t) 1) := by
          have hconst : ω_hat t ≤ ∫ _ in (1 : ℝ)..2, ω (min (2 * t) 1) :=
            intervalIntegral.integral_mono_on (by norm_num) (hω_hat_int t ht_pos)
              intervalIntegrable_const fun u hu =>
              hω_mono (Set.mem_Ici.mpr (le_min (le_max_right _ _) zero_le_one))
                (Set.mem_Ici.mpr (le_min (by positivity) zero_le_one))
                (min_le_min (by
                  rw [max_eq_left (mul_nonneg ht_pos (by linarith [hu.1]))]; nlinarith [hu.1, hu.2])
                  le_rfl)
          simp only [intervalIntegral.integral_const, smul_eq_mul] at hconst; linarith
        have h2t : min (2 * t) 1 ≤ δ := (min_le_left _ _).trans (by
          rw [abs_of_nonneg ht_pos] at ht; linarith [ht.trans_le (min_le_right _ _)])
        rw [abs_of_nonneg (hω_hat_nn t ht_pos)]
        exact (hle_top.trans (hδ _ (le_min (by positivity) zero_le_one) h2t)).trans_lt
          (half_lt_self hε)
    · let F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, ω_ext u
      have hF_cont : Continuous F :=
        intervalIntegral.continuous_primitive (fun _ _ => hω_ext_mono.intervalIntegrable) 0
      have haux : ContinuousAt (fun r : ℝ => r⁻¹ * (F (2 * r) - F r)) s :=
        (continuousAt_id.inv₀ hs_pos.ne').mul
          ((hF_cont.comp (continuous_const.mul continuous_id)).continuousAt.sub
            hF_cont.continuousAt)
      refine haux.congr (Filter.eventually_of_mem (Ioi_mem_nhds hs_pos) fun r hr => ?_)
      dsimp only [φ]; split_ifs with hr0
      · exact absurd hr.out (not_lt.mpr hr0)
      · dsimp only [ω_hat, F]
        rw [intervalIntegral.integral_comp_mul_left hr.out.ne' (f := ω_ext)]
        simp only [smul_eq_mul, mul_one, mul_comm r 2]
        rw [intervalIntegral.integral_interval_sub_left (μ := volume)
          hω_ext_mono.intervalIntegrable hω_ext_mono.intervalIntegrable]
  refine ⟨fun p => φ (1 - g p), hφ_cont.comp (continuous_const.sub hg_cont),
    h1g_qconc.monotone_comp hφ_mono,
    fun p => by change φ (1 - gauge U (-p)) = φ (1 - gauge U p); rw [gauge_neg hU_symm],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hlt : 0 < 1 - g p := sub_pos.mpr ((hg_lt p).mpr hp)
    dsimp only [φ]; split_ifs with h0
    · exfalso; linarith
    · have hle : H p ≤ ∫ _ in (1 : ℝ)..2, H p := by simp; linarith
      refine hle.trans (intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const (hω_hat_int _ hlt.le) fun t ht => ?_)
      have hst : 1 - g p ≤ min (max ((1 - g p) * t) 0) 1 := le_min
        (le_max_of_le_left (by nlinarith [ht.1, ht.2])) (by linarith [gauge_nonneg (s := U) p])
      exact (le_csSup (hA_bdd (1 - g p)) ⟨p, ⟨subset_closure hp, le_rfl⟩, rfl⟩).trans
        (hω_mono (Set.mem_Ici.mpr hlt.le)
          (Set.mem_Ici.mpr (le_min (le_max_right _ _) zero_le_one)) hst)
  · intro p hp; simp [φ, (hg_eq p).mpr hp]
  · intro p hp
    have hlt0 : 1 - g p < 0 := sub_neg.mpr (lt_of_not_ge fun hle => hp ((hg_le p).mp hle))
    dsimp only [φ]; simp only [hlt0.le, ↓reduceIte]; exact hlt0
  · obtain ⟨R, hR_pos, hR_le⟩ := hR
    rw [Filter.tendsto_atBot]; intro b
    have hlim : ∀ᶠ p : E n in Filter.cocompact (E n), R * (1 + max (-b) 1) ≤ ‖p‖ := by
      rw [← Metric.cobounded_eq_cocompact]; exact eventually_cobounded_le_norm _
    refine hlim.mono fun p hp => ?_
    have h1g : 1 - g p ≤ -max (-b) 1 := by
      have hdiv : 1 + max (-b) 1 ≤ ‖p‖ / R := (le_div_iff₀ hR_pos).mpr (by nlinarith)
      linarith [hR_le p]
    have h0 : 1 - g p ≤ 0 := h1g.trans (by linarith [le_max_right (-b) (1 : ℝ)])
    dsimp only [φ]; simp only [h0, ↓reduceIte]; linarith [le_max_left (-b) (1 : ℝ)]
  · intro p; dsimp only [φ]; split_ifs with hle0
    · exact hle0.trans hM_nn
    · have hle : ω_hat (1 - g p) ≤ ∫ _ in (1 : ℝ)..2, M :=
        intervalIntegral.integral_mono_on (by norm_num) (hω_hat_int _ (not_le.mp hle0).le)
          intervalIntegrable_const fun _ _ => hω_le_M _ (le_min (le_max_right _ _) zero_le_one)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith

/-- **Corollary 4.33, representation formula** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `cor:rep3`, `chapter-periodic.tex`, statement lines 1750–1762, proof lines
1774–1813):
under the one-well assumptions on `H, H₁, U` (omitting the unused `H₂` hypothesis, matching
`chapter-periodic.tex`, lines 1766–1767), if `osc V = max V - min V ≥ max_{Ū} H`, then
`H̄(p) = max{H̄₁(p), -min V}` for every `p ∈ ℝⁿ`. Uses the packet's gauge-modulus construction of
`H₂⁺` and `TRAN-THM-4-28-CLOSURE` (row 35 of `paper_registry/misprints/Tran2021.md`) in Theorem
4.28. -/
theorem effectiveHamiltonian_eq_max_of_le_oscillation {n : ℕ}
    {H H₁ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V)
    {y₀ y₁ : EuclideanSpace ℝ (Fin n)} (hV_min : ∀ y, V y₀ ≤ V y)
    (hV_max : ∀ y, V y ≤ V y₁) (hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y)) :
    ∀ p, effectiveHamiltonian hHV p = max (effectiveHamiltonian hH₁V p) (-V y₀) := by
  let _ := hV_max
  let V₀ : E n → ℝ := fun y => V y - V y₀
  have hV₀_cont : Continuous V₀ := hV.sub continuous_const
  have hV₀_per : IsPeriodic V₀ := fun k y => by simp only [V₀, hVp k y]
  have hV₀_nn : ∀ y, 0 ≤ V₀ y := fun y => sub_nonneg.mpr (hV_min y)
  have hV₀_zero : V₀ y₀ = 0 := sub_self (V y₀)
  have hHV_shift : (fun y q => (H q - V y) + V y₀) = fun y q => H q - V₀ y := by
    ext y q; dsimp only [V₀]; ring
  have hH₁V_shift : (fun y q => (H₁ q - V y) + V y₀) = fun y q => H₁ q - V₀ y := by
    ext y q; dsimp only [V₀]; ring
  have hHV₀ : IsPeriodicCoerciveHamiltonian (fun y q => H q - V₀ y) := by
    rw [← hHV_shift]
    exact ⟨hHV.continuous.add continuous_const, fun k y q => by simp only [hHV.periodic k y q],
      fun M => let ⟨R, hR⟩ := hHV.coercive (M - V y₀); ⟨R, fun y q hq => by linarith [hR y q hq]⟩⟩
  have hH₁V₀ : IsPeriodicCoerciveHamiltonian (fun y q => H₁ q - V₀ y) := by
    rw [← hH₁V_shift]
    exact ⟨hH₁V.continuous.add continuous_const, fun k y q => by simp only [hH₁V.periodic k y q],
      fun M => let ⟨R, hR⟩ := hH₁V.coercive (M - V y₀); ⟨R, fun y q hq => by linarith [hR y q hq]⟩⟩
  have hH_cont : Continuous H := continuous_of_sub_periodic hHV
  obtain ⟨hU_conv, hU_nhds, hU_symm, hR⟩ := isOpen_gauge_props hH_nn hH_min hU_open hU_bdd
    hH_zero hH₁_qconv hH₁_even hH₁_out hH₁_in
  obtain ⟨H2p, h2_cont, h2_qconc, h2_even, h2_in, h2_fr, h2_out, h2_lim, h2_le_M⟩ :=
    exists_large_osc_majorant hH_nn hH_min hH_cont hU_open hU_bdd hH_zero hU_conv hU_nhds hU_symm hR
  let Hp : E n → ℝ := fun p => max (H p) (H2p p)
  have hHp_coerc : IsPeriodicCoerciveHamiltonian (fun y q => Hp q - V₀ y) :=
    ⟨((hH_cont.max h2_cont).comp continuous_snd).sub (hV₀_cont.comp continuous_fst),
      fun k y q => by simp only [hV₀_per k y],
      fun M => let ⟨R, hR'⟩ := hHV₀.coercive M
        ⟨R, fun y q hq => (hR' y q hq).trans (sub_le_sub_right (le_max_left _ _) _)⟩⟩
  have hH₁_le_H : ∀ q, H₁ q ≤ H q := fun q => by
    by_cases h : q ∈ U
    · exact (hH₁_in q h).le.trans (hH_nn q)
    · exact (hH₁_out q h).le
  have hHp_max : ∀ q, Hp q = max (H₁ q) (H2p q) := fun q => by
    by_cases hq : q ∈ U
    · simp only [Hp, max_eq_right (h2_in q hq)]
      exact (max_eq_right ((hH₁_in q hq).le.trans ((hH_nn q).trans (h2_in q hq)))).symm
    · by_cases hqfr : q ∈ frontier U
      · have h0 : H q = 0 := (Set.ext_iff.mp hH_zero q).mpr hqfr
        simp [Hp, h0, (hH₁_out q hq).trans h0, h2_fr q hqfr]
      · have hnotcl : q ∉ closure U := fun hcl => hqfr ⟨hcl, by rwa [hU_open.interior_eq]⟩
        simp only [Hp, hH₁_out q hq, max_eq_left ((h2_out q hnotcl).le.trans (hH_nn q))]
  have hHp_zero : {q | Hp q = 0} = frontier U := by
    ext q; refine ⟨fun hq => hH_zero ▸ le_antisymm ((le_max_left _ _).trans_eq hq) (hH_nn q),
      fun hq => by have h0 : H q = 0 := hH_zero.symm.subset hq; simp [Hp, h0, h2_fr q hq]⟩
  have hH₁_outp : ∀ q ∉ U, H₁ q = Hp q := fun q hq => by
    rw [hH₁_out q hq]
    by_cases hqfr : q ∈ frontier U
    · have h0 : H q = 0 := (Set.ext_iff.mp hH_zero q).mpr hqfr; simp [Hp, h0, h2_fr q hqfr]
    · exact (max_eq_left ((h2_out q fun hcl => hqfr ⟨hcl, by rwa [hU_open.interior_eq]⟩).le.trans
        (hH_nn q))).symm
  obtain ⟨p_z, hp_z⟩ := hH_min
  have hHp_min : ∃ q, Hp q = 0 := ⟨p_z, (Set.ext_iff.mp hHp_zero p_z).mpr (hH_zero ▸ hp_z)⟩
  let M : ℝ := sSup (H '' closure U)
  have hM_le : M ≤ V₀ y₁ := csSup_le ⟨H p_z, p_z, frontier_subset_closure (hH_zero ▸ hp_z), rfl⟩
    (by rintro _ ⟨q, hq, rfl⟩; exact hosc q hq)
  intro p
  obtain ⟨c₂, hc₂, -⟩ :=
    existsUnique_isCellConstant_of_antiCoercive h2_cont h2_lim hV₀_cont hV₀_per p
  have hc₂_le_zero : c₂ ≤ 0 := by
    let K' : E n → E n → ℝ := fun y q => -H2p (-q) + V₀ y
    have hK' := isPeriodicCoerciveHamiltonian_reflect_anti h2_cont h2_lim hV₀_cont hV₀_per
    have hrefl : IsCellConstant K' (-p) (-c₂) := by
      have heq : (fun y q => -(H2p (-q) - V₀ y)) = K' := funext fun y => funext fun q => by ring
      simpa only [heq] using (isCellConstant_neg_iff (fun y q => H2p q - V₀ y) p c₂).mp hc₂
    have heff := effectiveHamiltonian_eq_of_isCellConstant hK' (-p) hrefl
    have hlow := continuous_le_effectiveHamiltonian hK' (f := fun y => -M + V₀ y)
      (continuous_const.add hV₀_cont : Continuous fun y => -M + V₀ y)
      (fun y q => by linarith [h2_le_M (-q)]) (-p) y₁
    have hV₀y₁ : V₀ y₁ = V y₁ - V y₀ := rfl
    linarith [hM_le, hV₀y₁]
  have hHp_eq : effectiveHamiltonian hHp_coerc p = max (effectiveHamiltonian hH₁V₀ p) 0 := by
    rw [effectiveHamiltonian_eq_max_of_oneWell (fun q => (hH_nn q).trans (le_max_left _ _))
        hHp_min hU_open hU_bdd hHp_zero
        (fun q => by change max (H (-q)) (H2p (-q)) = max (H q) (H2p q); rw [hH_even, h2_even])
        hHp_max hH₁_cont hH₁_qconv hH₁_even hH₁_outp hH₁_in h2_cont h2_qconc h2_even
        (fun q hq => (max_eq_right (h2_in q hq)).symm) h2_out h2_lim hV₀_cont hV₀_per hV₀_nn
        hV₀_zero hHp_coerc hH₁V₀ p hc₂]
    rcases le_or_gt 0 (effectiveHamiltonian hH₁V₀ p) with h1 | h1
    · rw [max_eq_left (hc₂_le_zero.trans h1), max_eq_left h1]
    · rw [max_eq_right (max_le h1.le hc₂_le_zero), max_eq_right h1.le]
  have hV₀_0 : 0 ≤ effectiveHamiltonian hHV₀ p := by
    simpa [hV₀_zero] using continuous_le_effectiveHamiltonian hHV₀ (f := fun y => -V₀ y)
      (hV₀_cont.neg : Continuous fun y => -V₀ y) (fun y q => by linarith [hH_nn q]) p y₀
  have hV₀_res : effectiveHamiltonian hHV₀ p = max (effectiveHamiltonian hH₁V₀ p) 0 :=
    le_antisymm ((effectiveHamiltonian_mono hHV₀ hHp_coerc
        (fun y q => sub_le_sub_right (le_max_left _ _) _) p).trans_eq hHp_eq)
      (max_le (effectiveHamiltonian_mono hH₁V₀ hHV₀
        (fun y q => sub_le_sub_right (hH₁_le_H q) _) p) hV₀_0)
  have hshift_H : effectiveHamiltonian hHV₀ p = effectiveHamiltonian hHV p + V y₀ := by
    convert hHV.effectiveHamiltonian_add_const (V y₀)
      (by rwa [hHV_shift] : IsPeriodicCoerciveHamiltonian (fun y q => (H q - V y) + V y₀)) p
      using 2; exact hHV_shift.symm
  have hshift_H₁ : effectiveHamiltonian hH₁V₀ p = effectiveHamiltonian hH₁V p + V y₀ := by
    convert hH₁V.effectiveHamiltonian_add_const (V y₀)
      (by rwa [hH₁V_shift] : IsPeriodicCoerciveHamiltonian (fun y q => (H₁ q - V y) + V y₀)) p
      using 2; exact hH₁V_shift.symm
  rw [hshift_H, hshift_H₁] at hV₀_res
  rcases le_or_gt (-V y₀) (effectiveHamiltonian hH₁V p) with h | h
  · rw [max_eq_left (by linarith : 0 ≤ effectiveHamiltonian hH₁V p + V y₀)] at hV₀_res
    rw [max_eq_left h]; linarith
  · rw [max_eq_right (by linarith : effectiveHamiltonian hH₁V p + V y₀ ≤ 0)] at hV₀_res
    rw [max_eq_right h.le]; linarith

/-- **Corollary 4.33, quasiconvexity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `cor:rep3`, `chapter-periodic.tex`, line 1761):
under the hypotheses of `effectiveHamiltonian_eq_max_of_le_oscillation`, `H̄` is level-set
quasiconvex on `ℝⁿ`. -/
theorem quasiconvexOn_effectiveHamiltonian_of_le_oscillation {n : ℕ}
    {H H₁ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V)
    {y₀ y₁ : EuclideanSpace ℝ (Fin n)} (hV_min : ∀ y, V y₀ ≤ V y)
    (hV_max : ∀ y, V y ≤ V y₁) (hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y)) :
    QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hHV) := by
  have heq := effectiveHamiltonian_eq_max_of_le_oscillation hH_nn hH_min hU_open hU_bdd
    hH_zero hH_even hH₁_cont hH₁_qconv hH₁_even hH₁_out hH₁_in hV hVp hV_min hV_max hosc hHV hH₁V
  have hqc := hH₁V.quasiconvexOn_effectiveHamiltonian
    (fun y => quasiconvexOn_sub_const hH₁_qconv (V y))
  rw [quasiconvexOn_iff_le_max] at hqc ⊢
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  rw [heq (a • p + b • q), heq p, heq q]
  exact max_le
    ((hqc.2 (mem_univ p) (mem_univ q) ha hb hab).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_left _ _))

/-- **Corollary 4.33, the formula** (Tran, `cor:rep3`, `chapter-periodic.tex`, statement
lines 1750–1762, proof lines 1774–1813). Let `H, H₁, H₂ : ℝⁿ → ℝ` satisfy the hypotheses of
Theorem 4.28 except the quasiconcavity of `H₂`: `min H = 0`; `{H = 0}` is the boundary of a
bounded open set `U`; `H` is even; `H = max H₁ H₂`; `H₁` is continuous, coercive, quasiconvex and
even, `H₁ = H` off `U` and `H₁ < 0` in `U`; `H₂` is continuous and even, `H₂ = H` in `U`,
`H₂ < 0` off the closure of `U` (the corrected reading, misprint 35, finding
`TRAN-THM-4-28-CLOSURE`) and `H₂ → -∞`. Let `V` be continuous and `ℤⁿ`-periodic with a minimum
point `y₀` and a maximum point `y₁`, and assume `osc V = V y₁ - V y₀ ≥ max_Ū H`. Then the
effective Hamiltonian of `H(p) - V(y)` is `max (H̄₁ p) (-min V)`, with `H̄₁` that of
`H₁(p) - V(y)`.

Coercivity and continuity of `H` and `H₁` are carried by `hHV` and `hH₁V`, the basic assumptions of
Chapter 4 for the two separable Hamiltonians. The book's `U` is a bounded domain; connectedness is
not used, so it is left out. The book's `max_Ū H = max H₂` is a consequence, not a hypothesis. -/
theorem effectiveHamiltonian_eq_max_of_large_oscillation {n : ℕ}
    {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂)
    (hH₂_even : ∀ p, H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
    (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Tendsto H₂ (cocompact _) atBot)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))
    (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hHV p = max (effectiveHamiltonian hH₁V p) (-V y₀) := by
  exact effectiveHamiltonian_eq_max_of_le_oscillation hH_nn hH_min hU_open hU_bdd hH_zero hH_even
    hH₁_cont hH₁_qconv hH₁_even hH₁_out hH₁_in hV hVp hy₀ hy₁ hosc hHV hH₁V p

/-- **Corollary 4.33, quasiconvexity** (Tran, `cor:rep3`, `chapter-periodic.tex`,
lines 1750–1762, "in particular"): under the hypotheses of
`effectiveHamiltonian_eq_max_of_large_oscillation`, the effective Hamiltonian of `H(p) - V(y)` is
level-set quasiconvex on `ℝⁿ`. The book derives it from the formula and the quasiconvexity of
`H̄₁`, the second half of Corollary 4.19, which it leaves as an exercise
(`chapter-periodic.tex`, lines 1160–1164). -/
theorem quasiconvexOn_effectiveHamiltonian_of_large_oscillation {n : ℕ}
    {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂)
    (hH₂_even : ∀ p, H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
    (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Tendsto H₂ (cocompact _) atBot)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y)) :
    QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hHV) := by
  exact quasiconvexOn_effectiveHamiltonian_of_le_oscillation hH_nn hH_min hU_open hU_bdd hH_zero
    hH_even hH₁_cont hH₁_qconv hH₁_even hH₁_out hH₁_in hV hVp hy₀ hy₁ hosc hHV hH₁V

/-! ### Corollary 4.32: radial case with truncated convex branch -/

/-- **Corollary 4.32** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
label `cor:rep2`, `chapter-periodic.tex`, lines 1701–1719):
in the radial one-well setting of Corollary 4.30 with truncated convex branch
`H̃₁(p) = max (ψ₁ ‖p‖) 0`, `H̄(p) = max{H̄̃₁(p), H̄₂(p)}` for every `p ∈ ℝⁿ`.

*Misprint note:* this uses the corrected truncated branch `max{ψ₁(r), 0}` and `H̃₁(p) = ψ̃₁(|p|)`
(misprints 11 and 12 of `paper_registry/misprints/Tran2021.md`), as well as `TRAN-THM-4-28-CLOSURE`
(row 35) through Corollary 4.30. -/
theorem effectiveHamiltonian_eq_max_of_radial_truncated {n : ℕ}
    {ψ ψ₁ ψ₂ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_zero_pos : 0 < ψ 0) (hψ_one : ψ 1 = 0)
    (hψ_lim : Filter.Tendsto ψ Filter.atTop Filter.atTop)
    (hψ_anti : StrictAntiOn ψ (Set.Icc 0 1)) (hψ_mono : StrictMonoOn ψ (Set.Ici 1))
    (hψ₁_cont : ContinuousOn ψ₁ (Set.Ici 0))
    (hψ₁_eq : Set.EqOn ψ₁ ψ (Set.Ici 1)) (hψ₁_mono : StrictMonoOn ψ₁ (Set.Icc 0 1))
    (hψ₂_cont : ContinuousOn ψ₂ (Set.Ici 0))
    (hψ₂_eq : Set.EqOn ψ₂ ψ (Set.Icc 0 1)) (hψ₂_anti : StrictAntiOn ψ₂ (Set.Ici 1))
    (hψ₂_lim : Filter.Tendsto ψ₂ Filter.atTop Filter.atBot)
    (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V)
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => ψ ‖p‖ - V y))
    (hHtilde₁V : IsPeriodicCoerciveHamiltonian (fun y p => max (ψ₁ ‖p‖) 0 - V y))
    (p : EuclideanSpace ℝ (Fin n)) {c₂ : ℝ}
    (hc₂ : IsCellConstant (fun y q => ψ₂ ‖q‖ - V y) p c₂) :
    effectiveHamiltonian hHV p = max (effectiveHamiltonian hHtilde₁V p) c₂ := by
  let _ := hψ₁_cont
  let ψk : ℕ → ℝ → ℝ := fun k r => if r ≤ 1 then (r - 1) / ((k : ℝ) + 1) else ψ r
  have hψk_eq : ∀ k, Set.EqOn (ψk k) ψ (Set.Ici 1) := fun k r hr => by
    dsimp only [ψk]; split_ifs with hle
    · simp [le_antisymm hle hr, hψ_one]
    · rfl
  have hψk_cont : ∀ k, ContinuousOn (ψk k) (Set.Ici 0) := fun k => by
    have h1 : ContinuousOn (ψk k) (Set.Icc 0 1) :=
      (((continuous_sub_right (1 : ℝ)).div_const ((k : ℝ) + 1)).continuousOn).congr
        fun r hr => by dsimp only [ψk]; simp only [hr.2, ↓reduceIte]
    have h2 : ContinuousOn (ψk k) (Set.Ici 1) :=
      (hψ_cont.mono (Set.Ici_subset_Ici.mpr zero_le_one)).congr fun r hr => hψk_eq k hr
    have h_union : Set.Icc (0 : ℝ) 1 ∪ Set.Ici 1 = Set.Ici 0 := Set.ext fun r => by
      simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨by rintro (⟨h0, _⟩ | h1) <;> linarith,
        fun h0 => (le_or_gt r 1).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr h.le)⟩
    exact h_union ▸ h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  have hψk_mono : ∀ k, StrictMonoOn (ψk k) (Set.Icc 0 1) := fun k a ha b hb hab => by
    dsimp only [ψk]; simp only [ha.2, hb.2, ↓reduceIte]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hH_coerc_k : ∀ k, IsPeriodicCoerciveHamiltonian (fun y q => ψk k ‖q‖ - V y) := fun k =>
    { continuous := ((continuous_radial_of_continuousOn (hψk_cont k)).comp continuous_snd).sub
        (hV.comp continuous_fst)
      periodic := fun j y q => by simp only [hVp j y]
      coercive := fun M => by
        obtain ⟨R, hR⟩ := hHV.coercive M
        exact ⟨max R 1, fun y q hq => by
          rw [hψk_eq k ((le_max_right _ _).trans hq)]; exact hR y q ((le_max_left _ _).trans hq)⟩ }
  have h_diff_k : ∀ k y (q : E n),
      |(ψk k ‖q‖ - V y) - (max (ψ₁ ‖q‖) 0 - V y)| ≤ 1 / ((k : ℝ) + 1) := fun k y q => by
    rw [show (ψk k ‖q‖ - V y) - (max (ψ₁ ‖q‖) 0 - V y) = ψk k ‖q‖ - max (ψ₁ ‖q‖) 0 by ring]
    rcases le_or_gt ‖q‖ 1 with hq | hq
    · have h1_le : ψ₁ ‖q‖ ≤ 0 := by
        have h := hψ₁_mono.monotoneOn ⟨norm_nonneg q, hq⟩ ⟨zero_le_one, le_rfl⟩ hq
        rwa [hψ₁_eq (by simp : (1 : ℝ) ∈ Set.Ici 1), hψ_one] at h
      rw [max_eq_right h1_le, sub_zero]
      dsimp only [ψk]; simp only [hq, ↓reduceIte, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [norm_nonneg q], by linarith⟩)
        (by positivity)
    · have hψ_nn : 0 ≤ ψ ‖q‖ := by
        simpa [hψ_one] using hψ_mono.monotoneOn (by simp) hq.le hq.le
      rw [hψ₁_eq hq.le, max_eq_left hψ_nn, hψk_eq k hq.le, sub_self, abs_zero]; positivity
  have h0_le : 0 ≤ effectiveHamiltonian hHtilde₁V p := by
    simpa [hy₀] using continuous_le_effectiveHamiltonian hHtilde₁V (f := fun y => -V y)
      (hV.neg : Continuous fun y => -V y) (fun y q => by linarith [le_max_right (ψ₁ ‖q‖) 0]) p y₀
  have heq_zero :
      effectiveHamiltonian hHV p = max (max (effectiveHamiltonian hHtilde₁V p) c₂) 0 := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rw [effectiveHamiltonian_eq_max_of_radial_oneWell hψ_cont hψ_zero_pos hψ_one hψ_lim
      hψ_anti hψ_mono (hψk_cont k) (hψk_eq k) (hψk_mono k) hψ₂_cont hψ₂_eq hψ₂_anti hψ₂_lim
      hV hVp hVnn hy₀ hHV (hH_coerc_k k) p hc₂, Real.dist_eq]
    exact ((abs_max_sub_max_le_abs _ _ 0).trans (abs_max_sub_max_le_abs _ _ c₂)).trans
      ((abs_effectiveHamiltonian_sub_le (hH_coerc_k k) hHtilde₁V (h_diff_k k) p).trans hk.le)
  rw [heq_zero, max_eq_left (h0_le.trans (le_max_left _ _))]

end PDEBase.HamiltonJacobi
end
