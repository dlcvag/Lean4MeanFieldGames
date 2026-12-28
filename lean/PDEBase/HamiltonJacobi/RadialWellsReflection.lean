/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.RadialWellsQuasiconcave
import PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell

/-!
# Reflection formulas for anti-coercive radial Hamiltonians

Helper module for `EffectiveHamiltonianTwoWells` and `EffectiveHamiltonianRadialWells`:
* `isCellConstant_reflect_shift_iff`: shifts and reflects `K(q) - V(y)` at `p` to
  `(a - K(-q)) - (b - V(y))` at `-p`, mapping cell constant `c` to `a - b - c`.
* `isCellConstant_eq_min_of_trunc_decreasing`: reflects
  `effectiveHamiltonian_eq_max_of_trunc_increasing` to show that for a strictly decreasing
  `g → -∞` and `R ≥ 0`, the cell constant of `min (g ‖q‖) (g R) - V y` is
  `min c (g R - max V)`.
* `twoWells_K_formulas`: Lemma 4.34 first paragraph (`chapter-periodic.tex`, lines 1912–1925),
  expressing any cell constant `k` of `min (φ₂ ‖q‖) (φ₃ ‖q‖) - W y` both as
  `min (min c₂ (H̄₃ p)) (φ 1 - W y₁)` (via `effectiveHamiltonian_eq_max_of_radial_oneWell`) and as
  `min ctilde₂ (H̄₃ p)` (via `effectiveHamiltonian_eq_max_of_radial_truncated`).

No new `def` is introduced.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Shifting and reflecting a separable Hamiltonian `K(q) - V(y)` at `p` sends cell constant `c`
to `a - b - c` for `(a - K(-q)) - (b - V(y))` at `-p`. -/
lemma isCellConstant_reflect_shift_iff {n : ℕ} (K V : E n → ℝ) (p : E n) (c a b : ℝ) :
    IsCellConstant (fun y q => K q - V y) p c ↔
      IsCellConstant (fun y q => (a - K (-q)) - (b - V y)) (-p) (a - b - c) := by
  have h1 := isCellConstant_neg_iff (fun y q => K q - V y) p c
  have h2 := (isCellConstant_add_const_iff (fun y q => -(K (-q) - V y)) (-p) (-c) (a - b)).symm
  convert h1.trans h2 using 2
  · ext y q; ring
  · ring

/-- **Truncated strictly decreasing radial branch**: for a continuous strictly decreasing
`g : [0, ∞) → ℝ` with `g → -∞` and `R ≥ 0`, the cell constant `ctilde` of
`min (g ‖q‖) (g R) - V y` at `p` satisfies `ctilde = min c (g R - V y₁)`, where `c` is a
cell constant of `g ‖q‖ - V y` at `p` and `V y ≤ V y₁`. -/
lemma isCellConstant_eq_min_of_trunc_decreasing {n : ℕ} {g : ℝ → ℝ} {V : E n → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_anti : StrictAntiOn g (Ici 0))
    (hg_lim : Tendsto g atTop atBot) {R : ℝ} (hR : 0 ≤ R)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₁ : E n} (hy₁ : ∀ y, V y ≤ V y₁)
    (p : E n) {c ctilde : ℝ}
    (hc : IsCellConstant (fun y q => g ‖q‖ - V y) p c)
    (hctilde : IsCellConstant (fun y q => min (g ‖q‖) (g R) - V y) p ctilde) :
    ctilde = min c (g R - V y₁) := by
  let f : ℝ → ℝ := fun r => -g r
  have hf_cont : ContinuousOn f (Ici 0) := hg_cont.neg
  have hf_mono : StrictMonoOn f (Ici 0) := fun a ha b hb hab => neg_lt_neg (hg_anti ha hb hab)
  have hf_lim : Tendsto f atTop atTop := tendsto_neg_atTop_iff.mpr hg_lim
  let W : E n → ℝ := fun y => V y₁ - V y
  have hW_cont : Continuous W := continuous_const.sub hV
  have hW_per : IsPeriodic W := fun k y => by simp only [W, hVp k y]
  have hy₁W : ∀ y, W y₁ ≤ W y := fun y => by
    dsimp only [W]
    linarith [hy₁ y]
  have hmin_cont : ContinuousOn (fun r => min (g r) (g R)) (Ici 0) :=
    hg_cont.inf continuousOn_const
  have hmin_lim : Tendsto (fun r => min (g r) (g R)) atTop atBot :=
    tendsto_atBot_mono (fun r => min_le_left _ _) hg_lim
  have hG_coerc : IsPeriodicCoerciveHamiltonian
      (fun y q => max (f ‖q‖) (f R) - W y) := by
    have hfmax : ContinuousOn (fun r => max (f r) (f R)) (Ici 0) := hf_cont.sup continuousOn_const
    have hfmax_lim : Tendsto (fun r => max (f r) (f R)) atTop atTop :=
      tendsto_atTop_mono (fun r => le_max_left _ _) hf_lim
    exact isPeriodicCoerciveHamiltonian_of_radial hfmax hfmax_lim hW_cont hW_per
  have hfW_coerc : IsPeriodicCoerciveHamiltonian (fun y q => f ‖q‖ - W y) :=
    isPeriodicCoerciveHamiltonian_of_radial hf_cont hf_lim hW_cont hW_per
  have hc_refl : IsCellConstant (fun y q => f ‖q‖ - W y) (-p) (0 - V y₁ - c) := by
    have := (isCellConstant_reflect_shift_iff (fun q => g ‖q‖) V p c 0 (V y₁)).mp hc
    simpa [f, W] using this
  have hctilde_refl :
      IsCellConstant (fun y q => max (f ‖q‖) (f R) - W y) (-p) (0 - V y₁ - ctilde) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q => min (g ‖q‖) (g R)) V p ctilde 0
      (V y₁)).mp hctilde
    have hfun : (fun y (q : E n) => (0 - min (g ‖-q‖) (g R)) - (V y₁ - V y)) =
        fun y q => max (f ‖q‖) (f R) - W y := by
      ext y q
      simp only [f, W, norm_neg, zero_sub]
      rcases le_total (g ‖q‖) (g R) with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
    rwa [hfun] at h1
  have heq_f : effectiveHamiltonian hfW_coerc (-p) = -V y₁ - c :=
    (effectiveHamiltonian_eq_of_isCellConstant hfW_coerc (-p) hc_refl).trans (by ring)
  have heq_G : effectiveHamiltonian hG_coerc (-p) = -V y₁ - ctilde :=
    (effectiveHamiltonian_eq_of_isCellConstant hG_coerc (-p) hctilde_refl).trans (by ring)
  have hmax := effectiveHamiltonian_eq_max_of_trunc_increasing hf_cont hf_mono hf_lim hR
    hW_cont hW_per hy₁W hG_coerc hfW_coerc (-p)
  rw [heq_G, heq_f] at hmax
  have hWy₁ : W y₁ = 0 := sub_self (V y₁)
  rw [hWy₁] at hmax
  dsimp only [f] at hmax
  have hmax_neg : max (-V y₁ - c) (-g R - 0) = -V y₁ - min c (g R - V y₁) := by
    rcases le_or_gt c (g R - V y₁) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h.le, max_eq_right (by linarith)]
      ring
  linarith [hmax, hmax_neg]

/-- **Lemma 4.34 first paragraph (`chapter-periodic.tex`, lines 1912–1925)**: for the decreasing
branch `φ₂`, increasing branch `φ₃`, and continuous periodic potential `W` with `W y ≤ W y₁`, any
cell constant `k` of `min (φ₂ ‖q‖) (φ₃ ‖q‖) - W y` at `p` equals both
`min (min c₂ (H̄₃ p)) (φ 1 - W y₁)` and `min c̃₂ (H̄₃ p)`. -/
lemma twoWells_K_formulas {n : ℕ} {φ φ₂ φ₃ : ℝ → ℝ} {W : E n → ℝ}
    (_hφ : ContinuousOn φ (Ici 0)) (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0)
    (hφ_lim : Tendsto φ atTop atTop) (hφ_mono₁ : StrictMonoOn φ (Icc 0 1))
    (hφ_anti : StrictAntiOn φ (Icc 1 2))
    (hφ₂ : ContinuousOn φ₂ (Ici 0)) (hφ₂_eq : EqOn φ₂ φ (Icc 1 2))
    (hφ₂_anti₁ : StrictAntiOn φ₂ (Icc 0 1)) (hφ₂_anti₂ : StrictAntiOn φ₂ (Ici 2))
    (hφ₂_lim : Tendsto φ₂ atTop atBot)
    (hφ₃ : ContinuousOn φ₃ (Ici 0)) (hφ₃_eq : EqOn φ₃ φ (Icc 0 1))
    (hφ₃_mono : StrictMonoOn φ₃ (Ici 1)) (hφ₃_gt : ∀ r, 1 < r → φ r < φ₃ r)
    (hW : Continuous W) (hWp : IsPeriodic W) {y₁ : E n} (hy₁ : ∀ y, W y ≤ W y₁)
    (hH₃W : IsPeriodicCoerciveHamiltonian (fun y q => φ₃ ‖q‖ - W y))
    (p : E n) {c₂ ctilde₂ k : ℝ}
    (hc₂ : IsCellConstant (fun y q => φ₂ ‖q‖ - W y) p c₂)
    (hctilde₂ : IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ 1) - W y) p ctilde₂)
    (hk : IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - W y) p k) :
    k = min (min c₂ (effectiveHamiltonian hH₃W p)) (φ 1 - W y₁) ∧
      k = min ctilde₂ (effectiveHamiltonian hH₃W p) := by
  let _ := hφ0; let _ := hφ2
  let ψ : ℝ → ℝ := fun r => φ 1 - min (φ₂ r) (φ₃ r)
  let ψ₁ : ℝ → ℝ := fun r => φ 1 - φ₂ r
  let ψ₂ : ℝ → ℝ := fun r => φ 1 - φ₃ r
  let Wtilde : E n → ℝ := fun y => W y₁ - W y
  have hWtilde_cont : Continuous Wtilde := continuous_const.sub hW
  have hWtilde_per : IsPeriodic Wtilde := fun j y => by simp only [Wtilde, hWp j y]
  have hWtilde_nn : ∀ y, 0 ≤ Wtilde y := fun y => sub_nonneg.mpr (hy₁ y)
  have hWtilde_y₁ : Wtilde y₁ = 0 := sub_self (W y₁)
  have hφ₂_anti_1 : StrictAntiOn φ₂ (Ici 1) := by
    refine fun a ha b hb hab => ?_
    rcases le_or_gt a 2 with ha2 | ha2 <;> rcases le_or_gt b 2 with hb2 | hb2
    · rw [hφ₂_eq ⟨ha, ha2⟩, hφ₂_eq ⟨hb, hb2⟩]; exact hφ_anti ⟨ha, ha2⟩ ⟨hb, hb2⟩ hab
    · have h1 := (hφ₂_eq ⟨ha, ha2⟩).symm ▸ (hφ_anti.antitoneOn ⟨ha, ha2⟩
        ⟨one_le_two, le_rfl⟩ ha2)
      rw [← hφ₂_eq ⟨one_le_two, le_rfl⟩] at h1
      exact (hφ₂_anti₂ (mem_Ici.mpr le_rfl) hb2.le hb2).trans_le h1
    · exfalso; linarith
    · exact hφ₂_anti₂ ha2.le hb2.le hab
  have hφ₃_mono_0 : StrictMonoOn φ₃ (Ici 0) :=
    strictMonoOn_glue_Icc_Ici zero_le_one
      (hφ_mono₁.congr fun x hx => (hφ₃_eq hx).symm) hφ₃_mono
  have hmin_eq_2 : ∀ r, 1 ≤ r → min (φ₂ r) (φ₃ r) = φ₂ r := fun r hr => by
    refine min_eq_left ?_
    rcases lt_or_eq_of_le hr with h1r | rfl
    · rcases le_or_gt r 2 with hr2 | hr2
      · rw [hφ₂_eq ⟨hr, hr2⟩]
        exact (hφ₃_gt r h1r).le
      · have hle2 : φ₂ r ≤ φ₂ 2 := hφ₂_anti₂.antitoneOn (mem_Ici.mpr le_rfl) hr2.le hr2.le
        have h21 : φ₂ 2 ≤ φ 1 := by
          rw [hφ₂_eq ⟨one_le_two, le_rfl⟩]
          exact hφ_anti.antitoneOn ⟨le_rfl, one_le_two⟩ ⟨one_le_two, le_rfl⟩ one_le_two
        have h13 : φ 1 ≤ φ₃ r := by
          rw [← hφ₃_eq ⟨zero_le_one, le_rfl⟩]
          exact hφ₃_mono.monotoneOn (mem_Ici.mpr le_rfl) hr hr
        exact hle2.trans (h21.trans h13)
    · rw [hφ₂_eq ⟨le_rfl, one_le_two⟩, hφ₃_eq ⟨zero_le_one, le_rfl⟩]
  have hmin_eq_3 : ∀ r ∈ Icc (0 : ℝ) 1, min (φ₂ r) (φ₃ r) = φ₃ r := fun r hr => by
    refine min_eq_right ?_
    have h3 : φ₃ r ≤ φ 1 := by
      rw [hφ₃_eq hr]
      exact hφ_mono₁.monotoneOn hr ⟨zero_le_one, le_rfl⟩ hr.2
    have h2 : φ 1 ≤ φ₂ r := by
      rw [← hφ₂_eq ⟨le_rfl, one_le_two⟩]
      exact hφ₂_anti₁.antitoneOn hr ⟨zero_le_one, le_rfl⟩ hr.2
    exact h3.trans h2
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    continuousOn_const.sub (hφ₂.inf hφ₃)
  have hψ_pos : 0 < ψ 0 := by
    have h01 : φ 0 < φ 1 := hφ_mono₁ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    dsimp only [ψ]
    rw [hmin_eq_3 0 ⟨le_rfl, zero_le_one⟩, hφ₃_eq ⟨le_rfl, zero_le_one⟩]
    linarith
  have hψ_one : ψ 1 = 0 := by
    dsimp only [ψ]
    rw [hmin_eq_3 1 ⟨zero_le_one, le_rfl⟩, hφ₃_eq ⟨zero_le_one, le_rfl⟩, sub_self]
  have hψ_lim : Tendsto ψ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hφ₂_lim (φ 1 - M)
    exact ⟨N, fun r hr => by
      dsimp only [ψ]
      linarith [min_le_left (φ₂ r) (φ₃ r), hN r hr]⟩
  have hψ_anti : StrictAntiOn ψ (Icc 0 1) := by
    intro a ha b hb hab
    dsimp only [ψ]
    rw [hmin_eq_3 a ha, hmin_eq_3 b hb, hφ₃_eq ha, hφ₃_eq hb]
    exact sub_lt_sub_left (hφ_mono₁ ha hb hab) (φ 1)
  have hψ_mono : StrictMonoOn ψ (Ici 1) := by
    intro a ha b hb hab
    dsimp only [ψ]
    rw [hmin_eq_2 a ha, hmin_eq_2 b hb]
    exact sub_lt_sub_left (hφ₂_anti_1 ha hb hab) (φ 1)
  have hψ₁_cont : ContinuousOn ψ₁ (Ici 0) := continuousOn_const.sub hφ₂
  have hψ₁_eq : EqOn ψ₁ ψ (Ici 1) := fun r hr => by
    dsimp only [ψ₁, ψ]
    rw [hmin_eq_2 r hr]
  have hψ₁_mono : StrictMonoOn ψ₁ (Icc 0 1) := fun a ha b hb hab =>
    sub_lt_sub_left (hφ₂_anti₁ ha hb hab) (φ 1)
  have hψ₂_cont : ContinuousOn ψ₂ (Ici 0) := continuousOn_const.sub hφ₃
  have hψ₂_eq : EqOn ψ₂ ψ (Icc 0 1) := fun r hr => by
    dsimp only [ψ₂, ψ]
    rw [hmin_eq_3 r hr]
  have hψ₂_anti : StrictAntiOn ψ₂ (Ici 1) := fun a ha b hb hab =>
    sub_lt_sub_left (hφ₃_mono ha hb hab) (φ 1)
  have hφ₃_lim : Tendsto φ₃ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hφ_lim
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    exact (hφ₃_gt r hr).le
  have hψ₂_lim : Tendsto ψ₂ atTop atBot := by
    rw [Filter.tendsto_atTop_atBot]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hφ₃_lim (φ 1 - M)
    exact ⟨N, fun r hr => by dsimp only [ψ₂]; linarith [hN r hr]⟩
  have hψW : IsPeriodicCoerciveHamiltonian (fun y q => ψ ‖q‖ - Wtilde y) :=
    isPeriodicCoerciveHamiltonian_of_radial hψ_cont hψ_lim hWtilde_cont hWtilde_per
  have hψ₁_lim : Tendsto ψ₁ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hφ₂_lim (φ 1 - M)
    exact ⟨N, fun r hr => by dsimp only [ψ₁]; linarith [hN r hr]⟩
  have hψ₁W : IsPeriodicCoerciveHamiltonian (fun y q => ψ₁ ‖q‖ - Wtilde y) :=
    isPeriodicCoerciveHamiltonian_of_radial hψ₁_cont hψ₁_lim hWtilde_cont hWtilde_per
  have hk_refl : IsCellConstant (fun y q => ψ ‖q‖ - Wtilde y) (-p) (φ 1 - W y₁ - k) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q => min (φ₂ ‖q‖) (φ₃ ‖q‖)) W p k
      (φ 1) (W y₁)).mp hk
    simpa [ψ, Wtilde, norm_neg] using h1
  have hc₂_refl : IsCellConstant (fun y q => ψ₁ ‖q‖ - Wtilde y) (-p) (φ 1 - W y₁ - c₂) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q => φ₂ ‖q‖) W p c₂ (φ 1) (W y₁)).mp hc₂
    simpa [ψ₁, Wtilde, norm_neg] using h1
  have hc₃_refl : IsCellConstant (fun y q => ψ₂ ‖q‖ - Wtilde y) (-p)
      (φ 1 - W y₁ - effectiveHamiltonian hH₃W p) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q => φ₃ ‖q‖) W p
      (effectiveHamiltonian hH₃W p) (φ 1) (W y₁)).mp (isCellConstant_effectiveHamiltonian hH₃W p)
    simpa [ψ₂, Wtilde, norm_neg] using h1
  have heq_k : effectiveHamiltonian hψW (-p) = φ 1 - W y₁ - k :=
    effectiveHamiltonian_eq_of_isCellConstant hψW (-p) hk_refl
  have heq_c₂ : effectiveHamiltonian hψ₁W (-p) = φ 1 - W y₁ - c₂ :=
    effectiveHamiltonian_eq_of_isCellConstant hψ₁W (-p) hc₂_refl
  have hrow1 := effectiveHamiltonian_eq_max_of_radial_oneWell hψ_cont hψ_pos hψ_one hψ_lim
    hψ_anti hψ_mono hψ₁_cont hψ₁_eq hψ₁_mono hψ₂_cont hψ₂_eq hψ₂_anti hψ₂_lim
    hWtilde_cont hWtilde_per hWtilde_nn hWtilde_y₁ hψW hψ₁W (-p) hc₃_refl
  rw [heq_k, heq_c₂] at hrow1
  have hk1 : k = min (min c₂ (effectiveHamiltonian hH₃W p)) (φ 1 - W y₁) := by
    rcases le_total c₂ (effectiveHamiltonian hH₃W p) with h1 | h1
    · rw [min_eq_left h1]
      rw [max_eq_left (by linarith : φ 1 - W y₁ - effectiveHamiltonian hH₃W p ≤ φ 1 - W y₁ - c₂)]
        at hrow1
      rcases le_total c₂ (φ 1 - W y₁) with h2 | h2
      · rw [min_eq_left h2]
        rw [max_eq_left (by linarith : 0 ≤ φ 1 - W y₁ - c₂)] at hrow1
        linarith
      · rw [min_eq_right h2]
        rw [max_eq_right (by linarith : φ 1 - W y₁ - c₂ ≤ 0)] at hrow1
        linarith
    · rw [min_eq_right h1]
      rw [max_eq_right (by linarith : φ 1 - W y₁ - c₂ ≤ φ 1 - W y₁ - effectiveHamiltonian hH₃W p)]
        at hrow1
      rcases le_total (effectiveHamiltonian hH₃W p) (φ 1 - W y₁) with h2 | h2
      · rw [min_eq_left h2]
        rw [max_eq_left (by linarith : 0 ≤ φ 1 - W y₁ - effectiveHamiltonian hH₃W p)] at hrow1
        linarith
      · rw [min_eq_right h2]
        rw [max_eq_right (by linarith : φ 1 - W y₁ - effectiveHamiltonian hH₃W p ≤ 0)] at hrow1
        linarith
  have hψtilde₁_cont : ContinuousOn (fun r => max (ψ₁ r) 0) (Ici 0) :=
    hψ₁_cont.sup continuousOn_const
  have hψtilde₁_lim : Tendsto (fun r => max (ψ₁ r) 0) atTop atTop :=
    tendsto_atTop_mono (fun r => le_max_left _ _) hψ₁_lim
  have hψtilde₁W : IsPeriodicCoerciveHamiltonian (fun y q => max (ψ₁ ‖q‖) 0 - Wtilde y) :=
    isPeriodicCoerciveHamiltonian_of_radial hψtilde₁_cont hψtilde₁_lim hWtilde_cont hWtilde_per
  have hctilde₂_refl : IsCellConstant (fun y q => max (ψ₁ ‖q‖) 0 - Wtilde y) (-p)
      (φ 1 - W y₁ - ctilde₂) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q => min (φ₂ ‖q‖) (φ 1)) W p ctilde₂
      (φ 1) (W y₁)).mp hctilde₂
    have hfun : (fun y (q : E n) => (φ 1 - min (φ₂ ‖-q‖) (φ 1)) - (W y₁ - W y)) =
        fun y q => max (ψ₁ ‖q‖) 0 - Wtilde y := by
      ext y q
      simp only [ψ₁, Wtilde, norm_neg]
      rcases le_total (φ₂ ‖q‖) (φ 1) with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
    rwa [hfun] at h1
  have heq_ctilde₂ : effectiveHamiltonian hψtilde₁W (-p) = φ 1 - W y₁ - ctilde₂ :=
    effectiveHamiltonian_eq_of_isCellConstant hψtilde₁W (-p) hctilde₂_refl
  have hrow2 := effectiveHamiltonian_eq_max_of_radial_truncated hψ_cont hψ_pos hψ_one hψ_lim
    hψ_anti hψ_mono hψ₁_cont hψ₁_eq hψ₁_mono hψ₂_cont hψ₂_eq hψ₂_anti hψ₂_lim
    hWtilde_cont hWtilde_per hWtilde_nn hWtilde_y₁ hψW hψtilde₁W (-p) hc₃_refl
  rw [heq_k, heq_ctilde₂] at hrow2
  have hk2 : k = min ctilde₂ (effectiveHamiltonian hH₃W p) := by
    rcases le_total ctilde₂ (effectiveHamiltonian hH₃W p) with h1 | h1
    · rw [min_eq_left h1]
      have hmax : φ 1 - W y₁ - effectiveHamiltonian hH₃W p ≤ φ 1 - W y₁ - ctilde₂ := by linarith
      rw [max_eq_left hmax] at hrow2
      linarith
    · rw [min_eq_right h1]
      have hmax : φ 1 - W y₁ - ctilde₂ ≤ φ 1 - W y₁ - effectiveHamiltonian hH₃W p := by linarith
      rw [max_eq_right hmax] at hrow2
      linarith
  exact ⟨hk1, hk2⟩

end PDEBase.HamiltonJacobi

end
