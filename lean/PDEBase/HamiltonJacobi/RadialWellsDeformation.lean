/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.RadialWellsQuasiconcave

/-!
# Steps 1–4 master radial splitting and deformation lemma

Helper module for `EffectiveHamiltonianTwoWells` and `EffectiveHamiltonianRadialWells`:
* `effectiveHamiltonian_eq_max_of_radial_split`: unifies Steps 1–4 of Lemma 4.34
  (`chapter-periodic.tex`, lines 1927–2003) and the inductive step of Theorem 4.35
  (`lines 2108–2126`) for `H q = max (H₁ q) (K q)` with threshold radius `R`, quasiconvex even
  `H₁`, anti-coercive `K`, quasiconcave auxiliary branch `H̃₂`, and nonnegative potential `V` with
  `V y₀ = 0`.

No new `def` is introduced.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Master splitting and deformation lemma (Steps 1–4 of Lemma 4.34 / Theorem 4.35)**:
if `H = max H₁ K ≥ 0` vanishes precisely on `{q | ‖q‖ = R}`, `H₁` is quasiconvex and even with
`H₁ = H` on `{R ≤ ‖q‖}` and `< 0` on `{‖q‖ < R}`, `K` tends to `-∞` with `K = H` on `{‖q‖ ≤ R}`,
`H̃₂` is continuous, quasiconcave, tends to `-∞`, and satisfies `H q ≤ H̃₂ q` whenever `H̃₂ q ≥ 0`,
and `hstep3` guarantees at each `σ ∈ [0, 1]` that `c_K(σ) ≥ 0` either equals `c̃₂(σ)` or already
dominates `H̄^σ(p)`, then `H̄ p = max 0 (max (H̄₁ p) k)`. -/
lemma effectiveHamiltonian_eq_max_of_radial_split {n : ℕ} {H H₁ K Htilde₂ V : E n → ℝ} {R : ℝ}
    (hH_nn : ∀ q, 0 ≤ H q) (hH_zero : ∀ q, H q = 0 ↔ ‖q‖ = R)
    (hH_max : ∀ q, H q = max (H₁ q) (K q))
    (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁) (hH₁_even : ∀ q, H₁ (-q) = H₁ q)
    (hH₁_out : ∀ q, R ≤ ‖q‖ → H₁ q = H q) (hH₁_in : ∀ q, ‖q‖ < R → H₁ q < 0)
    (hK_cont : Continuous K) (hK_lim : Tendsto K (cocompact (E n)) atBot)
    (hK_in : ∀ q, ‖q‖ ≤ R → K q = H q)
    (hHtilde₂_cont : Continuous Htilde₂) (hHtilde₂_qconc : QuasiconcaveOn ℝ Set.univ Htilde₂)
    (hHtilde₂_lim : Tendsto Htilde₂ (cocompact (E n)) atBot)
    (hHtilde₂_ge : ∀ q, 0 ≤ Htilde₂ q → H q ≤ Htilde₂ q)
    (hV : Continuous V) (hVp : IsPeriodic V) (hVnn : ∀ y, 0 ≤ V y)
    {y₀ : E n} (hy₀ : V y₀ = 0)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => H q - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y q => H₁ q - V y))
    (p : E n) {k : ℝ} (hk : IsCellConstant (fun y q => K q - V y) p k)
    (hstep3 : ∀ (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (c_K ctilde₂ : ℝ),
      IsCellConstant (fun y q => K q - σ * V y) p c_K →
      IsCellConstant (fun y q => Htilde₂ q - σ * V y) p ctilde₂ → 0 ≤ c_K →
      c_K = ctilde₂ ∨
        effectiveHamiltonian
          (isPeriodicCoerciveHamiltonian_scale_sub_radial hHV hV hVp hVnn hσ.2) p ≤ c_K) :
    effectiveHamiltonian hHV p = max 0 (max (effectiveHamiltonian hH₁V p) k) := by
  have hVsc : ∀ σ : ℝ, Continuous (fun y => σ * V y) ∧ IsPeriodic (fun y => σ * V y) :=
    fun σ => ⟨continuous_const.mul hV, fun j y => by simp only [hVp j y]⟩
  let hHσ : ∀ σ ≤ (1 : ℝ), IsPeriodicCoerciveHamiltonian (fun y q => H q - σ * V y) :=
    fun _ hσ1 => isPeriodicCoerciveHamiltonian_scale_sub_radial hHV hV hVp hVnn hσ1
  let hH₁σ : ∀ σ ≤ (1 : ℝ), IsPeriodicCoerciveHamiltonian (fun y q => H₁ q - σ * V y) :=
    fun _ hσ1 => isPeriodicCoerciveHamiltonian_scale_sub_radial hH₁V hV hVp hVnn hσ1
  have step3_at : ∀ (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) {c_K : ℝ},
      IsCellConstant (fun y q => K q - σ * V y) p c_K → 0 ≤ c_K →
      effectiveHamiltonian (hHσ σ hσ.2) p ≤ c_K := by
    intro σ hσ c_K hc_K hc_nn
    obtain ⟨ctilde₂, hctilde₂, -⟩ := existsUnique_isCellConstant_of_antiCoercive hHtilde₂_cont
      hHtilde₂_lim (hVsc σ).1 (hVsc σ).2 p
    rcases hstep3 σ hσ c_K ctilde₂ hc_K hctilde₂ hc_nn with rfl | hle
    · exact radial_step3_quasiconcave hHtilde₂_cont hHtilde₂_qconc hHtilde₂_lim hHtilde₂_ge
        (hVsc σ).1 (hVsc σ).2 (fun y => mul_nonneg hσ.1 (hVnn y)) (hHσ σ hσ.2) hctilde₂ hc_nn
    · exact hle
  -- Step 1: lower bounds and rough upper bound
  have h0_le : 0 ≤ effectiveHamiltonian hHV p := by
    simpa [hy₀] using continuous_le_effectiveHamiltonian hHV (f := fun y => -V y)
      hV.neg (fun y q => by linarith [hH_nn q]) p y₀
  have h1_le : effectiveHamiltonian hH₁V p ≤ effectiveHamiltonian hHV p :=
    effectiveHamiltonian_mono hH₁V hHV
      (fun y q => by rw [hH_max q]; exact sub_le_sub_right (le_max_left _ _) _) p
  have hk_le : k ≤ effectiveHamiltonian hHV p :=
    isCellConstant_le_effectiveHamiltonian hHV
      (fun y q => by rw [hH_max q]; exact sub_le_sub_right (le_max_right _ _) _) hk
  have hupp : effectiveHamiltonian hHV p ≤ H p :=
    (hHV.effectiveHamiltonian_rough_bounds p).2.trans
      (ciSup_le fun y => sub_le_self (H p) (hVnn y))
  refine le_antisymm ?_ (max_le h0_le (max_le h1_le hk_le))
  -- Step 2: 0 ≤ H̄₁ p
  rcases le_or_gt 0 (effectiveHamiltonian hH₁V p) with h1_pos | h1_neg
  · exact (radial_step2_quasiconvex hH₁_qconv hH₁_even hH₁_out hH₁_in hVnn hHV hH₁V h1_pos).trans
      (le_max_of_le_right (le_max_left _ _))
  -- Step 3: 0 ≤ k
  rcases le_or_gt 0 k with hk_pos | hk_neg
  · have h3 := step3_at 1 ⟨zero_le_one, le_rfl⟩ (by simpa only [one_mul] using hk) hk_pos
    have heq1 : effectiveHamiltonian hHV p ≤ effectiveHamiltonian (hHσ 1 le_rfl) p :=
      effectiveHamiltonian_mono hHV (hHσ 1 le_rfl) (fun y q => by simp) p
    exact (heq1.trans h3).trans (le_max_of_le_right (le_max_right _ _))
  -- Step 4: H̄₁ p < 0 and k < 0 => H̄ p ≤ 0
  suffices hle0 : effectiveHamiltonian hHV p ≤ 0 from hle0.trans (le_max_left _ _)
  rcases lt_trichotomy ‖p‖ R with hp_lt | hp_eq | hp_gt
  · -- Case ‖p‖ < R: deform K(q) - σ V(y)
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV hVp).subset_closedBall (0 : ℝ)
    have hB_nn : 0 ≤ B := (norm_nonneg (V 0)).trans (by simpa using hB ⟨0, rfl⟩)
    have hVB : ∀ y, |V y| ≤ B := fun y => by
      have h1 := hB ⟨y, rfl⟩
      rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    have hcK_ex : ∀ σ : ℝ, ∃! c : ℝ, IsCellConstant (fun y q => K q - σ * V y) p c :=
      fun σ => existsUnique_isCellConstant_of_antiCoercive hK_cont hK_lim (hVsc σ).1 (hVsc σ).2 p
    let fK : ℝ → ℝ := fun σ => (hcK_ex σ).exists.choose
    have hfK_spec : ∀ σ, IsCellConstant (fun y q => K q - σ * V y) p (fK σ) :=
      fun σ => (hcK_ex σ).exists.choose_spec
    have hfK_cont : ContinuousOn fK (Icc (0 : ℝ) 1) := by
      refine continuousOn_Icc_of_lip_radial hB_nn fun σ₁ _ σ₂ _ => ?_
      refine abs_isCellConstant_sub_le_of_antiCoercive hK_cont hK_lim hK_cont hK_lim
        (hVsc σ₁).1 (hVsc σ₁).2 (hVsc σ₂).1 (hVsc σ₂).2
        (fun y q => ?_) (hfK_spec σ₁) (hfK_spec σ₂)
      have heq : (K q - σ₁ * V y) - (K q - σ₂ * V y) = (σ₂ - σ₁) * V y := by ring
      rw [heq, abs_mul, abs_sub_comm σ₂ σ₁, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVB y) (abs_nonneg _)
    have hfK_zero : fK 0 = K p := by
      have hrb := isCellConstant_rough_bounds (K := fun y q => K q - 0 * V y) (p := p)
        (continuous_const.sub (hVsc 0).1) (fun _ _ => by simp only [zero_mul]) (hfK_spec 0)
      exact eq_of_rough_const_radial
        ⟨by convert hrb.1 using 2; simp, by convert hrb.2 using 2; simp⟩
    have hfK_one : fK 1 = k :=
      (hcK_ex 1).unique (hfK_spec 1) (by simpa only [one_mul] using hk)
    have hKp_pos : 0 < K p := by
      have hne : H p ≠ 0 := fun h0 => hp_lt.ne ((hH_zero p).mp h0)
      rw [hK_in p hp_lt.le]
      exact lt_of_le_of_ne (hH_nn p) hne.symm
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hfK_cont
      ⟨hfK_one ▸ hk_neg.le, hfK_zero ▸ hKp_pos.le⟩
    have hs_le := step3_at s hs (hfK_spec s) (by linarith [hfs])
    have hmono := effectiveHamiltonian_mono hHV (hHσ s hs.2)
      (fun y q => by linarith [mul_le_of_le_one_left (hVnn y) hs.2]) p
    linarith [hfs, hs_le, hmono]
  · -- Case ‖p‖ = R: H p = 0
    have h0 : H p = 0 := (hH_zero p).mpr hp_eq
    linarith
  · -- Case ‖p‖ > R: deform H₁(q) - σ V(y)
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV hVp).subset_closedBall (0 : ℝ)
    have hB_nn : 0 ≤ B := (norm_nonneg (V 0)).trans (by simpa using hB ⟨0, rfl⟩)
    have hVB : ∀ y, |V y| ≤ B := fun y => by
      have h1 := hB ⟨y, rfl⟩
      rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    let f₁ : ℝ → ℝ := fun σ => if h : σ ≤ 1 then effectiveHamiltonian (hH₁σ σ h) p else 0
    have hf₁_eq : ∀ (σ : ℝ) (hσ : σ ≤ 1), f₁ σ = effectiveHamiltonian (hH₁σ σ hσ) p :=
      fun σ hσ => by dsimp only [f₁]; split_ifs; rfl
    have hf₁_cont : ContinuousOn f₁ (Icc (0 : ℝ) 1) := by
      refine continuousOn_Icc_of_lip_radial hB_nn fun σ₁ hσ₁ σ₂ hσ₂ => ?_
      rw [hf₁_eq σ₁ hσ₁.2, hf₁_eq σ₂ hσ₂.2]
      refine abs_effectiveHamiltonian_sub_le (hH₁σ σ₁ hσ₁.2) (hH₁σ σ₂ hσ₂.2)
        (fun y q => ?_) p
      have heq : (H₁ q - σ₁ * V y) - (H₁ q - σ₂ * V y) = (σ₂ - σ₁) * V y := by ring
      rw [heq, abs_mul, abs_sub_comm σ₂ σ₁, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVB y) (abs_nonneg _)
    have hf₁_zero : f₁ 0 = H₁ p := by
      rw [hf₁_eq 0 zero_le_one]
      have hrb := (hH₁σ 0 zero_le_one).effectiveHamiltonian_rough_bounds p
      exact eq_of_rough_const_radial
        ⟨by convert hrb.1 using 2; simp, by convert hrb.2 using 2; simp⟩
    have hf₁_one : f₁ 1 = effectiveHamiltonian hH₁V p := by
      rw [hf₁_eq 1 le_rfl]
      exact le_antisymm
        (effectiveHamiltonian_mono (hH₁σ 1 le_rfl) hH₁V (fun y q => by simp) p)
        (effectiveHamiltonian_mono hH₁V (hH₁σ 1 le_rfl) (fun y q => by simp) p)
    have hH₁p_pos : 0 < H₁ p := by
      have hne : H p ≠ 0 := fun h0 => hp_gt.ne' ((hH_zero p).mp h0)
      rw [hH₁_out p hp_gt.le]
      exact lt_of_le_of_ne (hH_nn p) hne.symm
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf₁_cont
      ⟨hf₁_one ▸ h1_neg.le, hf₁_zero ▸ hH₁p_pos.le⟩
    rw [hf₁_eq s hs.2] at hfs
    have hs_le := radial_step2_quasiconvex hH₁_qconv hH₁_even hH₁_out hH₁_in
      (fun y => mul_nonneg hs.1 (hVnn y)) (hHσ s hs.2) (hH₁σ s hs.2) (by linarith [hfs])
    have hmono := effectiveHamiltonian_mono hHV (hHσ s hs.2)
      (fun y q => by linarith [mul_le_of_le_one_left (hVnn y) hs.2]) p
    linarith [hfs, hs_le, hmono]

end PDEBase.HamiltonJacobi

end
