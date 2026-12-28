/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.RadialWellsDeformation
import PDEBase.HamiltonJacobi.RadialWellsReflection

/-!
# Recursive formulas and evenness for radial Hamiltonians with several wells

Helper module for `EffectiveHamiltonianRadialWells`, carrying out the inductive step of Theorem 4.35
(`chapter-periodic.tex`, lines 2090–2126) in two halves plus an evenness induction:
* `radialWells_k_formula`: proves the second formula
  `k = min (min (H̄ₘ₋₁ p) c) (φ (s (2 * m - 1)) - V y₁)` directly for all `m ≥ 1` by reflecting at
  `φ (s (2 * m - 1))`, applying `effectiveHamiltonian_eq_max_of_radial_split`, and closing Step 3
  uniformly via the supergradient Lipschitz bound `lipschitzWith_of_forall_isSupergradient_norm_le`
  and `IsSubgradient`.
* `radialWells_H_formula`: proves the first formula
  `H̄ₘ p = max (max k (Φ̄₂ₘ p)) (φ (s (2 * m)) - V y₀)` directly for all `m ≥ 1` by shifting to
  `φ (s (2 * m))` and `V - V y₀` and closing Step 3 via `isCellConstant_eq_min_of_trunc_decreasing`
  and `radialWells_k_formula`.
* `radialWells_even_aux`: proves evenness of `H̄ₘ` and of cell constants of `k_{m-1}(‖·‖) - V` by
  induction on `m = d + 1` using `isRadialWellProfile_pred` and `isRadialWellBranches_pred`.

No new `def` is introduced.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains AnalysisBase.Convex

open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A Fréchet subgradient `ξ` of a `C`-Lipschitz function `u : ℝⁿ → ℝ` has `‖ξ‖ ≤ C`. -/
private lemma norm_le_of_lipschitzWith_of_isSubgradient {n : ℕ} {C : ℝ≥0} {u : E n → ℝ}
    (hu : LipschitzWith C u) {x ξ : E n} (hξ : IsSubgradient u x ξ) :
    ‖ξ‖ ≤ (C : ℝ) := by
  by_cases h0 : ξ = 0
  · simp [h0]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hξ ε hε)
  let t : ℝ := δ / (2 * ‖ξ‖)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let h : E n := t • ξ
  have hh_norm : ‖h‖ = t * ‖ξ‖ := by
    simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hh_dist : dist h 0 < δ := by
    rw [dist_zero_right, hh_norm]
    have ht_mul : t * ‖ξ‖ = δ / 2 := by dsimp only [t]; field_simp [hξ_pos.ne']
    linarith
  have hsub := hδ hh_dist
  have hinner : inner ℝ ξ h = t * ‖ξ‖ ^ 2 := by
    simp only [h, inner_smul_right, real_inner_self_eq_norm_sq]
  have hlip : u (x + h) - u x ≤ (C : ℝ) * ‖h‖ := by
    have h1 := le_abs_self (u (x + h) - u x)
    have h2 : |u (x + h) - u x| = dist (u (x + h)) (u x) := (Real.dist_eq _ _).symm
    have h3 := hu.dist_le_mul (x + h) x
    have h4 : dist (x + h) x = ‖h‖ := by simp [dist_eq_norm]
    rw [h4] at h3
    linarith
  have hm_pos : 0 < t * ‖ξ‖ := mul_pos ht_pos hξ_pos
  have hmul : ‖ξ‖ * (t * ‖ξ‖) ≤ ((C : ℝ) + ε) * (t * ‖ξ‖) := by
    rw [hinner, hh_norm] at hsub
    rw [hh_norm] at hlip
    have : t * ‖ξ‖ ^ 2 = ‖ξ‖ * (t * ‖ξ‖) := by ring
    linarith
  exact le_of_mul_le_mul_right hmul hm_pos

/-- **Theorem 4.35, second formula (`chapter-periodic.tex`, lines 2090–2101)**: for any radial well
profile `φ` with `m ≥ 1` wells and monotone branches `φs`, any cell constant `k` of
`min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y` at `p` equals
`min (min (H̄ₘ₋₁ p) c) (φ (s (2 * m - 1)) - V y₁)`. -/
lemma radialWells_k_formula {n m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    {V : E n → ℝ} (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : E n}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hHm1V : IsPeriodicCoerciveHamiltonian
      (fun y q => max (φ ‖q‖) (φs (2 * m - 2) ‖q‖) - V y))
    (p : E n) {k c : ℝ}
    (hk : IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k)
    (hc : IsCellConstant (fun y q => φs (2 * m - 1) ‖q‖ - V y) p c) :
    k = min (min (effectiveHamiltonian hHm1V p) c) (φ (s (2 * m - 1)) - V y₁) := by
  let _ := hy₀
  have hm1 : 1 ≤ m := hφ.one_le
  have h2m_1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  have h2m_2 : 2 * m - 2 = 2 * (m - 1) := by omega
  have h2m_0 : 2 * m = 2 * (m - 1) + 2 := by omega
  let R' : ℝ := s (2 * m - 1)
  have hR'_pos : 0 < R' := hφ.s_pos (by omega) (by omega)
  let φ_pred : ℝ → ℝ := fun r => max (φ r) (φs (2 * m - 2) r)
  let K_branch : ℝ → ℝ := fun r => min (φ r) (φs (2 * m - 1) r)
  let ψ : ℝ → ℝ := fun r => φ R' - K_branch r
  let ψ₁ : ℝ → ℝ := fun r => φ R' - φ_pred r
  let ψ₂ : ℝ → ℝ := fun r => φ R' - φs (2 * m - 1) r
  let Htilde₂_r : ℝ → ℝ := fun r => φ R' - φs (2 * m - 2) r
  let W : E n → ℝ := fun y => V y₁ - V y
  have hW_cont : Continuous W := continuous_const.sub hV
  have hW_per : IsPeriodic W := fun j y => by simp only [W, hVp j y]
  have hW_nn : ∀ y, 0 ≤ W y := fun y => sub_nonneg.mpr (hy₁ y)
  have hWy₁ : W y₁ = 0 := sub_self (V y₁)
  have hodd_cont : ContinuousOn (φs (2 * m - 1)) (Ici 0) := by
    rw [h2m_1]; exact hφs.continuousOn_odd (m - 1) (by omega)
  have hodd_anti : StrictAntiOn (φs (2 * m - 1)) (Ici 0) := by
    rw [h2m_1]; exact hφs.strictAntiOn_odd (m - 1) (by omega)
  have hodd_lim : Tendsto (φs (2 * m - 1)) atTop atBot := by
    rw [h2m_1]; exact hφs.tendsto_odd (m - 1) (by omega)
  have hodd_eq : EqOn (φs (2 * m - 1)) φ (Icc (s (2 * m - 1)) (s (2 * m))) := by
    rw [h2m_1, h2m_0]; exact hφs.eqOn_odd (m - 1) (by omega)
  have heven_cont : ContinuousOn (φs (2 * m - 2)) (Ici 0) := by
    rw [h2m_2]; exact hφs.continuousOn_even (m - 1) (by omega)
  have heven_mono : StrictMonoOn (φs (2 * m - 2)) (Ici 0) := by
    rw [h2m_2]; exact hφs.strictMonoOn_even (m - 1) (by omega)
  have heven_lim : Tendsto (φs (2 * m - 2)) atTop atTop := by
    rw [h2m_2]; exact hφs.tendsto_even (m - 1) (by omega)
  have heven_eq : EqOn (φs (2 * m - 2)) φ (Icc (s (2 * m - 2)) (s (2 * m - 1))) := by
    rw [h2m_2, h2m_1]; exact hφs.eqOn_even (m - 1) (by omega)
  have hR'_lt_2m : s (2 * m - 1) < s (2 * m) := hφ.s_strictMono (by omega) (by omega)
  have h2m2_lt_R' : s (2 * m - 2) < s (2 * m - 1) := hφ.s_strictMono (by omega) (by omega)
  have hodd_R' : φs (2 * m - 1) R' = φ R' := hodd_eq ⟨le_rfl, hR'_lt_2m.le⟩
  have heven_R' : φs (2 * m - 2) R' = φ R' := heven_eq ⟨h2m2_lt_R'.le, le_rfl⟩
  have hψ_nn_zero : ∀ q : E n, 0 ≤ ψ ‖q‖ ∧ (ψ ‖q‖ = 0 ↔ ‖q‖ = R') := fun q => by
    have hqn : 0 ≤ ‖q‖ := norm_nonneg q
    rcases le_or_gt ‖q‖ (s (2 * m)) with hq2m | hq2m
    · have hK : K_branch ‖q‖ = φ ‖q‖ := hφs.k_eq_phi_on_Icc hφ ⟨hqn, hq2m⟩
      obtain ⟨hle, heq⟩ := hφ.le_prev_max ⟨hqn, hq2m⟩
      dsimp only [ψ, R'] at hle heq ⊢
      rw [hK]
      exact ⟨sub_nonneg.mpr hle, ⟨fun h => heq.mp (by linarith), fun h => by rw [h, sub_self]⟩⟩
    · have hR'_lt : R' < ‖q‖ := hR'_lt_2m.trans hq2m
      have hK : K_branch ‖q‖ = φs (2 * m - 1) ‖q‖ := hφs.k_eq_odd_on_Ici hφ hR'_lt.le
      have hlt : φs (2 * m - 1) ‖q‖ < φs (2 * m - 1) R' :=
        hodd_anti hR'_pos.le hqn hR'_lt
      rw [hodd_R'] at hlt
      dsimp only [ψ]
      rw [hK]
      exact ⟨by linarith, ⟨fun h => absurd h (by linarith), fun h => absurd h hR'_lt.ne'⟩⟩
  have hψ_max : ∀ q : E n, ψ ‖q‖ = max (ψ₂ ‖q‖) (ψ₁ ‖q‖) := fun q => by
    dsimp only [ψ, ψ₁, ψ₂, K_branch, φ_pred]
    rw [hφs.k_eq_min_hm1_odd hφ (norm_nonneg q)]
    rcases le_total (max (φ ‖q‖) (φs (2 * m - 2) ‖q‖)) (φs (2 * m - 1) ‖q‖) with h | h
    · rw [min_eq_left h, max_eq_right (sub_le_sub_left h _)]
    · rw [min_eq_right h, max_eq_left (sub_le_sub_left h _)]
  have hψ₂_mono : StrictMonoOn ψ₂ (Ici 0) := fun a ha b hb hab =>
    sub_lt_sub_left (hodd_anti ha hb hab) _
  have hψ₂_qconv : QuasiconvexOn ℝ Set.univ (fun q : E n => ψ₂ ‖q‖) :=
    quasiconvexOn_radial_of_monoOn hψ₂_mono.monotoneOn
  have hψ₂_cont : ContinuousOn ψ₂ (Ici 0) := continuousOn_const.sub hodd_cont
  have hψ₂_lim : Tendsto ψ₂ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hodd_lim (φ R' - M)
    exact ⟨N, fun r hr => by dsimp only [ψ₂]; linarith [hN r hr]⟩
  have hψ₂_out : ∀ q : E n, R' ≤ ‖q‖ → ψ₂ ‖q‖ = ψ ‖q‖ := fun q hq => by
    dsimp only [ψ₂, ψ, K_branch]
    rw [hφs.k_eq_odd_on_Ici hφ hq]
  have hψ₂_in : ∀ q : E n, ‖q‖ < R' → ψ₂ ‖q‖ < 0 := fun q hq => by
    have hlt := hodd_anti (norm_nonneg q) hR'_pos.le hq
    rw [hodd_R'] at hlt
    dsimp only [ψ₂]
    linarith
  have hψ₁_cont_r : ContinuousOn ψ₁ (Ici 0) :=
    continuousOn_const.sub (hφ.continuousOn.sup heven_cont)
  have hψ₁_cont : Continuous (fun q : E n => ψ₁ ‖q‖) :=
    continuous_radial_of_continuousOn hψ₁_cont_r
  have hψ₁_lim_r : Tendsto ψ₁ atTop atBot := by
    rw [Filter.tendsto_atTop_atBot]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hφ.tendsto_atTop (φ R' - M)
    exact ⟨N, fun r hr => by
      dsimp only [ψ₁, φ_pred]
      linarith [le_max_left (φ r) (φs (2 * m - 2) r), hN r hr]⟩
  have hψ₁_lim : Tendsto (fun q : E n => ψ₁ ‖q‖) (cocompact (E n)) atBot :=
    tendsto_radial_atBot hψ₁_lim_r
  have hψ₁_in : ∀ q : E n, ‖q‖ ≤ R' → ψ₁ ‖q‖ = ψ ‖q‖ := fun q hq => by
    dsimp only [ψ₁, ψ, φ_pred, K_branch]
    rw [hφs.hm1_eq_phi_on_Icc hφ ⟨norm_nonneg q, hq⟩,
      hφs.k_eq_phi_on_Icc hφ ⟨norm_nonneg q, hq.trans hR'_lt_2m.le⟩]
  have hHt₂_cont : Continuous (fun q : E n => Htilde₂_r ‖q‖) :=
    continuous_radial_of_continuousOn (continuousOn_const.sub heven_cont)
  have hHt₂_anti : StrictAntiOn Htilde₂_r (Ici 0) := fun a ha b hb hab =>
    sub_lt_sub_left (heven_mono ha hb hab) _
  have hHt₂_qconc : QuasiconcaveOn ℝ Set.univ (fun q : E n => Htilde₂_r ‖q‖) :=
    quasiconcaveOn_radial_of_antiOn hHt₂_anti.antitoneOn
  have hHt₂_lim_r : Tendsto Htilde₂_r atTop atBot := by
    rw [Filter.tendsto_atTop_atBot]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 heven_lim (φ R' - M)
    exact ⟨N, fun r hr => by dsimp only [Htilde₂_r]; linarith [hN r hr]⟩
  have hHt₂_lim : Tendsto (fun q : E n => Htilde₂_r ‖q‖) (cocompact (E n)) atBot :=
    tendsto_radial_atBot hHt₂_lim_r
  have hHt₂_ge : ∀ q : E n, 0 ≤ Htilde₂_r ‖q‖ → ψ ‖q‖ ≤ Htilde₂_r ‖q‖ := fun q hq => by
    have hle_R' : ‖q‖ ≤ R' := by
      by_contra hgt
      have hlt : φs (2 * m - 2) R' < φs (2 * m - 2) ‖q‖ :=
        heven_mono hR'_pos.le (norm_nonneg q) (lt_of_not_ge hgt)
      rw [heven_R'] at hlt
      dsimp only [Htilde₂_r] at hq
      linarith
    rw [← hψ₁_in q hle_R']
    dsimp only [ψ₁, φ_pred, Htilde₂_r]
    linarith [le_max_right (φ ‖q‖) (φs (2 * m - 2) ‖q‖)]
  have hψ_cont_r : ContinuousOn ψ (Ici 0) := continuousOn_const.sub (hφ.continuousOn.inf hodd_cont)
  have hψ_lim_r : Tendsto ψ atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hodd_lim (φ R' - M)
    exact ⟨N, fun r hr => by
      dsimp only [ψ, K_branch]
      linarith [min_le_right (φ r) (φs (2 * m - 1) r), hN r hr]⟩
  have hψW : IsPeriodicCoerciveHamiltonian (fun y q => ψ ‖q‖ - W y) :=
    isPeriodicCoerciveHamiltonian_of_radial hψ_cont_r hψ_lim_r hW_cont hW_per
  have hψ₂W : IsPeriodicCoerciveHamiltonian (fun y q => ψ₂ ‖q‖ - W y) :=
    isPeriodicCoerciveHamiltonian_of_radial hψ₂_cont hψ₂_lim hW_cont hW_per
  have hstep3 : ∀ (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (c_K ctilde₂ : ℝ),
      IsCellConstant (fun y q => ψ₁ ‖q‖ - σ * W y) (-p) c_K →
      IsCellConstant (fun y q => Htilde₂_r ‖q‖ - σ * W y) (-p) ctilde₂ → 0 ≤ c_K →
      c_K = ctilde₂ ∨
        effectiveHamiltonian
          (isPeriodicCoerciveHamiltonian_scale_sub_radial hψW hW_cont hW_per hW_nn hσ.2)
          (-p) ≤ c_K := by
    intro σ hσ c_K ctilde₂ hc_K _ hc_nn
    right
    let Wσ : E n → ℝ := fun y => σ * W y
    have hWσ_nn : ∀ y, 0 ≤ Wσ y := fun y => mul_nonneg hσ.1 (hW_nn y)
    have hcell : IsCellConstant (fun y q => φ_pred ‖q‖ - (-Wσ y)) p (φ R' - c_K) := by
      have h1 : IsCellConstant (fun y q => (φ R' - φ_pred ‖q‖) - Wσ y) (-p) c_K := hc_K
      have h2 := (isCellConstant_reflect_shift_iff (fun q : E n => φ_pred ‖q‖) (fun y => -Wσ y)
        p (φ R' - c_K) (φ R') 0).symm
      have hfun1 : (fun y (q : E n) => (φ R' - φ_pred ‖-q‖) - (0 - -Wσ y)) =
          fun y q => (φ R' - φ_pred ‖q‖) - Wσ y := by
        ext y q
        simp [norm_neg]
      rw [hfun1] at h2
      have hval : φ R' - 0 - (φ R' - c_K) = c_K := by ring
      rw [hval] at h2
      exact h2.mp h1
    obtain ⟨w, hw_cont, hw_per, hw_sol⟩ := hcell
    let u : E n → ℝ := fun x => inner ℝ p x + w x
    have hu_cont : Continuous u := ((innerSL ℝ p).continuous).add hw_cont
    have hu_lip : LipschitzWith ⟨R', hR'_pos.le⟩ u := by
      refine lipschitzWith_of_forall_isSupergradient_norm_le hu_cont fun x ξ hξ => ?_
      have hsub_sup : ξ - p ∈ frechetSuperdiff w x := by
        rw [mem_frechetSuperdiff]
        intro ε hε
        filter_upwards [hξ ε hε] with h hh
        have hid : inner ℝ p (x + h) = inner ℝ p x + inner ℝ p h := inner_add_right _ _ _
        have hsub : inner ℝ (ξ - p) h = inner ℝ ξ h - inner ℝ p h := inner_sub_left _ _ _
        dsimp only [u] at hh
        linarith
      have hle := hw_sol.1.le_zero trivial hsub_sup
      have harg : p + (ξ - p) = ξ := by abel
      dsimp only at hle
      rw [harg] at hle
      have hφ_le : φ_pred ‖ξ‖ ≤ φ R' := by linarith [hWσ_nn x]
      change ‖ξ‖ ≤ (⟨R', hR'_pos.le⟩ : ℝ≥0)
      by_contra hgt
      have hlt : φs (2 * m - 2) R' < φs (2 * m - 2) ‖ξ‖ :=
        heven_mono hR'_pos.le (norm_nonneg ξ) (lt_of_not_ge hgt)
      rw [heven_R'] at hlt
      have hbig : φ R' < φ_pred ‖ξ‖ := lt_of_lt_of_le hlt (le_max_right _ _)
      linarith
    let v : E n → ℝ := -w
    have hv_cont : Continuous v := hw_cont.neg
    have hv_per : IsPeriodic v := fun j y => by simp only [v, Pi.neg_apply, hw_per j y]
    have hψWσ := isPeriodicCoerciveHamiltonian_scale_sub_radial hψW hW_cont hW_per hW_nn hσ.2
    refine (hψWσ.isLeast_effectiveHamiltonian (-p)).2 ⟨v, hv_cont, hv_per, ?_⟩
    intro y _ q hq
    rw [frechetSuperdiffWithin_univ] at hq
    have hq_sub : -q ∈ frechetSubdiff w y := by
      simpa [v] using (frechetSubdiff_neg_iff (-v) y (-q)).mp (by simpa [v, neg_neg] using hq)
    have hξ_sub : IsSubgradient u y (p + -q) := by
      intro ε hε
      rw [mem_frechetSubdiff] at hq_sub
      filter_upwards [hq_sub ε hε] with h hh
      have hid : inner ℝ p (y + h) = inner ℝ p y + inner ℝ p h := inner_add_right _ _ _
      have hadd : inner ℝ (p + -q) h = inner ℝ p h + inner ℝ (-q) h := inner_add_left _ _ _
      dsimp only [u]
      linarith
    have hnorm : ‖p + -q‖ ≤ R' := norm_le_of_lipschitzWith_of_isSubgradient hu_lip hξ_sub
    have hnorm' : ‖-p + q‖ ≤ R' := by
      have heq : -p + q = -(p + -q) := by abel
      rwa [heq, norm_neg]
    have hψ_eq : ψ ‖-p + q‖ = φ R' - φ_pred ‖p + -q‖ := by
      have h1 := hψ₁_in (-p + q) hnorm'
      have heq : -p + q = -(p + -q) := by abel
      rw [← h1]
      dsimp only [ψ₁]
      rw [heq, norm_neg]
    have hge := hw_sol.2.nonneg trivial hq_sub
    change ψ ‖-p + q‖ - σ * W y - c_K ≤ 0
    rw [hψ_eq]
    dsimp only [Wσ] at hge
    linarith
  have hk_refl : IsCellConstant (fun y q => ψ ‖q‖ - W y) (-p) (φ R' - V y₁ - k) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q : E n => K_branch ‖q‖) V p k
      (φ R') (V y₁)).mp hk
    have hfun : (fun y (q : E n) => (φ R' - K_branch ‖-q‖) - (V y₁ - V y)) =
        fun y q => ψ ‖q‖ - W y := by
      ext y q; simp [ψ, W, norm_neg]
    rwa [hfun] at h1
  have hc_refl : IsCellConstant (fun y q => ψ₂ ‖q‖ - W y) (-p) (φ R' - V y₁ - c) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q : E n => φs (2 * m - 1) ‖q‖) V p c
      (φ R') (V y₁)).mp hc
    have hfun : (fun y (q : E n) => (φ R' - φs (2 * m - 1) ‖-q‖) - (V y₁ - V y)) =
        fun y q => ψ₂ ‖q‖ - W y := by
      ext y q; simp [ψ₂, W, norm_neg]
    rwa [hfun] at h1
  have hHm1_refl : IsCellConstant (fun y q => ψ₁ ‖q‖ - W y) (-p)
      (φ R' - V y₁ - effectiveHamiltonian hHm1V p) := by
    have h1 := (isCellConstant_reflect_shift_iff (fun q : E n => φ_pred ‖q‖) V p
      (effectiveHamiltonian hHm1V p) (φ R') (V y₁)).mp
      (isCellConstant_effectiveHamiltonian hHm1V p)
    have hfun : (fun y (q : E n) => (φ R' - φ_pred ‖-q‖) - (V y₁ - V y)) =
        fun y q => ψ₁ ‖q‖ - W y := by
      ext y q; simp [ψ₁, W, norm_neg]
    rwa [hfun] at h1
  have hsplit := effectiveHamiltonian_eq_max_of_radial_split
    (fun q => (hψ_nn_zero q).1) (fun q => (hψ_nn_zero q).2) hψ_max
    hψ₂_qconv (fun q => by simp) hψ₂_out hψ₂_in
    hψ₁_cont hψ₁_lim hψ₁_in hHt₂_cont hHt₂_qconc hHt₂_lim hHt₂_ge
    hW_cont hW_per hW_nn hWy₁ hψW hψ₂W (-p) hHm1_refl hstep3
  rw [effectiveHamiltonian_eq_of_isCellConstant hψW (-p) hk_refl,
    effectiveHamiltonian_eq_of_isCellConstant hψ₂W (-p) hc_refl] at hsplit
  rcases le_total (effectiveHamiltonian hHm1V p) c with h1 | h1
  · rw [min_eq_left h1]
    rw [max_eq_right (by linarith : φ R' - V y₁ - c ≤ φ R' - V y₁ - effectiveHamiltonian hHm1V p)]
      at hsplit
    rcases le_total (effectiveHamiltonian hHm1V p) (φ R' - V y₁) with h2 | h2
    · rw [min_eq_left h2]
      rw [max_eq_right (by linarith : 0 ≤ φ R' - V y₁ - effectiveHamiltonian hHm1V p)] at hsplit
      linarith
    · rw [min_eq_right h2]
      rw [max_eq_left (by linarith : φ R' - V y₁ - effectiveHamiltonian hHm1V p ≤ 0)] at hsplit
      linarith
  · rw [min_eq_right h1]
    rw [max_eq_left (by linarith : φ R' - V y₁ - effectiveHamiltonian hHm1V p ≤ φ R' - V y₁ - c)]
      at hsplit
    rcases le_total c (φ R' - V y₁) with h2 | h2
    · rw [min_eq_left h2]
      rw [max_eq_right (by linarith : 0 ≤ φ R' - V y₁ - c)] at hsplit
      linarith
    · rw [min_eq_right h2]
      rw [max_eq_left (by linarith : φ R' - V y₁ - c ≤ 0)] at hsplit
      linarith

/-- **Theorem 4.35, first formula (`chapter-periodic.tex`, lines 2090–2101)**: for any radial well
profile `φ` with `m ≥ 1` wells and monotone branches `φs`,
`H̄ₘ p = max (max k (Φ̄₂ₘ p)) (φ (s (2 * m)) - V y₀)`. -/
lemma radialWells_H_formula {n m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    {V : E n → ℝ} (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : E n}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hΦV : IsPeriodicCoerciveHamiltonian (fun y q => φs (2 * m) ‖q‖ - V y))
    (p : E n) {k : ℝ}
    (hk : IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k) :
    effectiveHamiltonian hHV p =
      max (max k (effectiveHamiltonian hΦV p)) (φ (s (2 * m)) - V y₀) := by
  have hm1 : 1 ≤ m := hφ.one_le
  have h2m_1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  have h2m_2 : 2 * m - 2 = 2 * (m - 1) := by omega
  have h2m_0 : 2 * m = 2 * (m - 1) + 2 := by omega
  let R : ℝ := s (2 * m)
  have hR_pos : 0 < R := hφ.s_pos (by omega) (by omega)
  have hR'_lt_R : s (2 * m - 1) < R := hφ.s_strictMono (by omega) (by omega)
  have hR'_nonneg : 0 ≤ s (2 * m - 1) := hφ.s_nonneg (by omega)
  let W : E n → ℝ := fun y => V y - V y₀
  have hW_cont : Continuous W := hV.sub continuous_const
  have hW_per : IsPeriodic W := fun j y => by simp only [W, hVp j y]
  have hW_nn : ∀ y, 0 ≤ W y := fun y => sub_nonneg.mpr (hy₀ y)
  have hWy₀ : W y₀ = 0 := sub_self (V y₀)
  have hWy₁ : ∀ y, W y ≤ W y₁ := fun y => sub_le_sub_right (hy₁ y) (V y₀)
  let a : ℝ := φ R - V y₀
  let H_r : ℝ → ℝ := fun r => φ r - φ R
  let H₁_r : ℝ → ℝ := fun r => φs (2 * m) r - φ R
  let K_r : ℝ → ℝ := fun r => min (φ r) (φs (2 * m - 1) r) - φ R
  let Ht₂_r : ℝ → ℝ := fun r => min (φs (2 * m - 1) r) (φ (s (2 * m - 1))) - φ R
  have hodd_cont : ContinuousOn (φs (2 * m - 1)) (Ici 0) := by
    rw [h2m_1]; exact hφs.continuousOn_odd (m - 1) (by omega)
  have hodd_anti : StrictAntiOn (φs (2 * m - 1)) (Ici 0) := by
    rw [h2m_1]; exact hφs.strictAntiOn_odd (m - 1) (by omega)
  have hodd_lim : Tendsto (φs (2 * m - 1)) atTop atBot := by
    rw [h2m_1]; exact hφs.tendsto_odd (m - 1) (by omega)
  have hodd_eq : EqOn (φs (2 * m - 1)) φ (Icc (s (2 * m - 1)) R) := by
    dsimp only [R]; rw [h2m_1, h2m_0]; exact hφs.eqOn_odd (m - 1) (by omega)
  have hodd_R : φs (2 * m - 1) R = φ R := hodd_eq ⟨hR'_lt_R.le, le_rfl⟩
  have hodd_R' : φs (2 * m - 1) (s (2 * m - 1)) = φ (s (2 * m - 1)) :=
    hodd_eq ⟨le_rfl, hR'_lt_R.le⟩
  have heven_cont : ContinuousOn (φs (2 * m)) (Ici 0) :=
    hφs.continuousOn_even m le_rfl
  have heven_mono : StrictMonoOn (φs (2 * m)) (Ici 0) :=
    hφs.strictMonoOn_even m le_rfl
  have heven_eq : EqOn (φs (2 * m)) φ (Ici R) := hφs.eqOn_last
  have heven_lim : Tendsto (φs (2 * m)) atTop atTop := hφs.tendsto_even m le_rfl
  have heven_R : φs (2 * m) R = φ R := heven_eq (mem_Ici.mpr le_rfl)
  have hpred_cont : ContinuousOn (φs (2 * m - 2)) (Ici 0) := by
    rw [h2m_2]; exact hφs.continuousOn_even (m - 1) (by omega)
  have hpred_lim : Tendsto (φs (2 * m - 2)) atTop atTop := by
    rw [h2m_2]; exact hφs.tendsto_even (m - 1) (by omega)
  have hH_nn_zero : ∀ q : E n, 0 ≤ H_r ‖q‖ ∧ (H_r ‖q‖ = 0 ↔ ‖q‖ = R) := fun q => by
    obtain ⟨hle, heq⟩ := hφ.le_last (norm_nonneg q)
    dsimp only [H_r, R] at hle heq ⊢
    exact ⟨sub_nonneg.mpr hle, ⟨fun h => heq.mp (by linarith), fun h => by rw [h, sub_self]⟩⟩
  have hH_max : ∀ q : E n, H_r ‖q‖ = max (H₁_r ‖q‖) (K_r ‖q‖) := fun q => by
    have hdec := hφs.phi_eq_max_last_k hφ (norm_nonneg q)
    dsimp only [H_r, H₁_r, K_r]
    conv_lhs => rw [hdec]
    exact (max_sub_sub_right (φs (2 * m) ‖q‖) (min (φ ‖q‖) (φs (2 * m - 1) ‖q‖)) (φ R)).symm
  have hH₁_mono : StrictMonoOn H₁_r (Ici 0) := fun a ha b hb hab =>
    sub_lt_sub_right (heven_mono ha hb hab) _
  have hH₁_qconv : QuasiconvexOn ℝ Set.univ (fun q : E n => H₁_r ‖q‖) :=
    quasiconvexOn_radial_of_monoOn hH₁_mono.monotoneOn
  have hH₁_out : ∀ q : E n, R ≤ ‖q‖ → H₁_r ‖q‖ = H_r ‖q‖ := fun q hq => by
    dsimp only [H₁_r, H_r]; rw [heven_eq hq]
  have hH₁_in : ∀ q : E n, ‖q‖ < R → H₁_r ‖q‖ < 0 := fun q hq => by
    have hlt := heven_mono (norm_nonneg q) hR_pos.le hq
    rw [heven_R] at hlt
    dsimp only [H₁_r]; linarith
  have hK_cont : Continuous (fun q : E n => K_r ‖q‖) :=
    continuous_radial_of_continuousOn ((hφ.continuousOn.inf hodd_cont).sub continuousOn_const)
  have hK_lim : Tendsto (fun q : E n => K_r ‖q‖) (cocompact (E n)) atBot := by
    refine tendsto_radial_atBot ?_
    rw [Filter.tendsto_atTop_atBot]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hodd_lim (M + φ R)
    exact
        ⟨N,
        fun r hr => by dsimp only [K_r]; linarith [min_le_right (φ r) (φs (2 * m - 1) r), hN r hr]⟩
  have hK_in : ∀ q : E n, ‖q‖ ≤ R → K_r ‖q‖ = H_r ‖q‖ := fun q hq => by
    dsimp only [K_r, H_r]; rw [hφs.k_eq_phi_on_Icc hφ ⟨norm_nonneg q, hq⟩]
  have hHt₂_cont : Continuous (fun q : E n => Ht₂_r ‖q‖) :=
    continuous_radial_of_continuousOn ((hodd_cont.inf continuousOn_const).sub continuousOn_const)
  have hHt₂_anti : AntitoneOn Ht₂_r (Ici 0) := fun a ha b hb hab =>
    sub_le_sub_right (inf_le_inf_right _ (hodd_anti.antitoneOn ha hb hab)) _
  have hHt₂_qconc : QuasiconcaveOn ℝ Set.univ (fun q : E n => Ht₂_r ‖q‖) :=
    quasiconcaveOn_radial_of_antiOn hHt₂_anti
  have hHt₂_lim : Tendsto (fun q : E n => Ht₂_r ‖q‖) (cocompact (E n)) atBot := by
    refine tendsto_radial_atBot ?_
    rw [Filter.tendsto_atTop_atBot]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hodd_lim (M + φ R)
    exact ⟨N, fun r hr => by
      dsimp only [Ht₂_r]; linarith [min_le_left (φs (2 * m - 1) r) (φ (s (2 * m - 1))), hN r hr]⟩
  have hHt₂_ge : ∀ q : E n, 0 ≤ Ht₂_r ‖q‖ → H_r ‖q‖ ≤ Ht₂_r ‖q‖ := fun q hq => by
    have hle_R : ‖q‖ ≤ R := by
      by_contra hgt
      have hlt : φs (2 * m - 1) ‖q‖ < φs (2 * m - 1) R :=
        hodd_anti hR_pos.le (norm_nonneg q) (lt_of_not_ge hgt)
      rw [hodd_R] at hlt
      dsimp only [Ht₂_r] at hq
      linarith [min_le_left (φs (2 * m - 1) ‖q‖) (φ (s (2 * m - 1)))]
    have hle_prev := (hφ.le_prev_max ⟨norm_nonneg q, hle_R⟩).1
    dsimp only [H_r, Ht₂_r]
    rcases le_or_gt ‖q‖ (s (2 * m - 1)) with h1 | h1
    · have h2 : φ (s (2 * m - 1)) ≤ φs (2 * m - 1) ‖q‖ := by
        rw [← hodd_R']; exact hodd_anti.antitoneOn (norm_nonneg q) hR'_nonneg h1
      rw [min_eq_right h2]
      linarith
    · rw [hodd_eq ⟨h1.le, hle_R⟩, min_eq_left hle_prev]
  have hHW : IsPeriodicCoerciveHamiltonian (fun y q => H_r ‖q‖ - W y) :=
    isPeriodicCoerciveHamiltonian_of_radial (hφ.continuousOn.sub continuousOn_const)
      (by
        rw [Filter.tendsto_atTop_atTop]
        intro M
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hφ.tendsto_atTop (M + φ R)
        exact ⟨N, fun r hr => by dsimp only [H_r]; linarith [hN r hr]⟩)
      hW_cont hW_per
  have hH₁W : IsPeriodicCoerciveHamiltonian (fun y q => H₁_r ‖q‖ - W y) :=
    isPeriodicCoerciveHamiltonian_of_radial (heven_cont.sub continuousOn_const)
      (by
        rw [Filter.tendsto_atTop_atTop]
        intro M
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 heven_lim (M + φ R)
        exact ⟨N, fun r hr => by dsimp only [H₁_r]; linarith [hN r hr]⟩)
      hW_cont hW_per
  have hstep3 : ∀ (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (c_K ctilde₂ : ℝ),
      IsCellConstant (fun y q => K_r ‖q‖ - σ * W y) p c_K →
      IsCellConstant (fun y q => Ht₂_r ‖q‖ - σ * W y) p ctilde₂ → 0 ≤ c_K →
      c_K = ctilde₂ ∨
        effectiveHamiltonian
          (isPeriodicCoerciveHamiltonian_scale_sub_radial hHW hW_cont hW_per hW_nn hσ.2) p ≤
              c_K := by
    intro σ hσ c_K ctilde₂ hc_K hctilde₂ _
    let Wσ : E n → ℝ := fun y => σ * W y
    have hWσ_cont : Continuous Wσ := continuous_const.mul hW_cont
    have hWσ_per : IsPeriodic Wσ := fun j y => by simp only [Wσ, hW_per j y]
    have hy₀Wσ : ∀ y, Wσ y₀ ≤ Wσ y := fun y =>
      mul_le_mul_of_nonneg_left (by rw [hWy₀]; exact hW_nn y) hσ.1
    have hy₁Wσ : ∀ y, Wσ y ≤ Wσ y₁ := fun y => mul_le_mul_of_nonneg_left (hWy₁ y) hσ.1
    have hk_shift : IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - Wσ y) p
        (c_K + φ R) := by
      have h1 := (isCellConstant_add_const_iff (fun y q => K_r ‖q‖ - Wσ y) p c_K (φ R)).mpr hc_K
      have hfun : (fun y (q : E n) => (K_r ‖q‖ - Wσ y) + φ R) =
          fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - Wσ y := by
        ext y q; dsimp only [K_r]; ring
      rwa [hfun] at h1
    have hctilde₂_shift : IsCellConstant
        (fun y q => min (φs (2 * m - 1) ‖q‖) (φs (2 * m - 1) (s (2 * m - 1))) - Wσ y) p
        (ctilde₂ + φ R) := by
      have h1 := (isCellConstant_add_const_iff (fun y q => Ht₂_r ‖q‖ - Wσ y) p ctilde₂
        (φ R)).mpr hctilde₂
      have hfun : (fun y (q : E n) => (Ht₂_r ‖q‖ - Wσ y) + φ R) =
          fun y q => min (φs (2 * m - 1) ‖q‖) (φs (2 * m - 1) (s (2 * m - 1))) - Wσ y := by
        ext y q; dsimp only [Ht₂_r]; rw [hodd_R']; ring
      rwa [hfun] at h1
    obtain ⟨c_odd, hc_odd, -⟩ := existsUnique_isCellConstant_of_antiCoercive
      (continuous_radial_of_continuousOn hodd_cont) (tendsto_radial_atBot hodd_lim)
      hWσ_cont hWσ_per p
    have htrunc := isCellConstant_eq_min_of_trunc_decreasing hodd_cont hodd_anti hodd_lim
      hR'_nonneg hWσ_cont hWσ_per hy₁Wσ p hc_odd hctilde₂_shift
    rw [hodd_R'] at htrunc
    have hHm1Wσ : IsPeriodicCoerciveHamiltonian
        (fun y q => max (φ ‖q‖) (φs (2 * m - 2) ‖q‖) - Wσ y) :=
      isPeriodicCoerciveHamiltonian_of_radial (hφ.continuousOn.sup hpred_cont)
        (tendsto_atTop_mono (fun r => le_max_left _ _) hφ.tendsto_atTop) hWσ_cont hWσ_per
    have hk_eq := radialWells_k_formula hφ hφs hWσ_cont hWσ_per hy₀Wσ hy₁Wσ hHm1Wσ p hk_shift hc_odd
    have hk_eq' : c_K + φ R = min (effectiveHamiltonian hHm1Wσ p) (ctilde₂ + φ R) := by
      rw [hk_eq, htrunc]
      ac_rfl
    rcases le_total (ctilde₂ + φ R) (effectiveHamiltonian hHm1Wσ p) with hle | hle
    · left; rw [min_eq_right hle] at hk_eq'; linarith
    · right
      rw [min_eq_left hle] at hk_eq'
      have hHWσ := isPeriodicCoerciveHamiltonian_scale_sub_radial hHW hW_cont hW_per hW_nn hσ.2
      have hφWσ : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - Wσ y) :=
        isPeriodicCoerciveHamiltonian_of_radial hφ.continuousOn hφ.tendsto_atTop hWσ_cont hWσ_per
      have hmono : effectiveHamiltonian hφWσ p ≤ effectiveHamiltonian hHm1Wσ p :=
        effectiveHamiltonian_mono hφWσ hHm1Wσ
          (fun y q => sub_le_sub_right (le_max_left _ _) _) p
      have hshift_H : IsCellConstant (fun y q => H_r ‖q‖ - Wσ y) p
          (effectiveHamiltonian hφWσ p - φ R) := by
        have h1 := (isCellConstant_add_const_iff (fun y q => φ ‖q‖ - Wσ y) p
          (effectiveHamiltonian hφWσ p) (-φ R)).mpr (isCellConstant_effectiveHamiltonian hφWσ p)
        have hfun : (fun y (q : E n) => (φ ‖q‖ - Wσ y) + -φ R) =
            fun y q => H_r ‖q‖ - Wσ y := by
          ext y q; dsimp only [H_r]; ring
        rwa [hfun] at h1
      have heq_H : effectiveHamiltonian hHWσ p = effectiveHamiltonian hφWσ p - φ R :=
        effectiveHamiltonian_eq_of_isCellConstant hHWσ p hshift_H
      linarith
  have hk_shift : IsCellConstant (fun y q => K_r ‖q‖ - W y) p (k - a) := by
    have h1 := (isCellConstant_add_const_iff (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y)
      p k (-a)).mpr hk
    have hfun : (fun y (q : E n) => (min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) + -a) =
        fun y q => K_r ‖q‖ - W y := by
      ext y q; dsimp only [K_r, W, a]; ring
    rwa [hfun] at h1
  have hHV_shift : IsPeriodicCoerciveHamiltonian (fun y q => (H_r ‖q‖ - W y) + a) := by
    have hfun : (fun y (q : E n) => (H_r ‖q‖ - W y) + a) = fun y q => φ ‖q‖ - V y := by
      ext y q; dsimp only [H_r, W, a]; ring
    rwa [hfun]
  have hΦV_shift : IsPeriodicCoerciveHamiltonian (fun y q => (H₁_r ‖q‖ - W y) + a) := by
    have hfun : (fun y (q : E n) => (H₁_r ‖q‖ - W y) + a) = fun y q => φs (2 * m) ‖q‖ - V y := by
      ext y q; dsimp only [H₁_r, W, a]; ring
    rwa [hfun]
  have hsplit := effectiveHamiltonian_eq_max_of_radial_split
    (fun q => (hH_nn_zero q).1) (fun q => (hH_nn_zero q).2) hH_max
    hH₁_qconv (fun q => by simp) hH₁_out hH₁_in
    hK_cont hK_lim hK_in hHt₂_cont hHt₂_qconc hHt₂_lim hHt₂_ge
    hW_cont hW_per hW_nn hWy₀ hHW hH₁W p hk_shift hstep3
  have heq_H : effectiveHamiltonian hHV p = effectiveHamiltonian hHW p + a := by
    have h1 := hHW.effectiveHamiltonian_add_const a hHV_shift p
    have h2 : effectiveHamiltonian hHV p = effectiveHamiltonian hHV_shift p :=
      effectiveHamiltonian_eq_of_isCellConstant hHV p (by
        have hfun : (fun y (q : E n) => (H_r ‖q‖ - W y) + a) = fun y q => φ ‖q‖ - V y := by
          ext y q; dsimp only [H_r, W, a]; ring
        rw [← hfun]
        exact isCellConstant_effectiveHamiltonian hHV_shift p)
    rw [h2, h1]
  have heq_Φ : effectiveHamiltonian hΦV p = effectiveHamiltonian hH₁W p + a := by
    have h1 := hH₁W.effectiveHamiltonian_add_const a hΦV_shift p
    have h2 : effectiveHamiltonian hΦV p = effectiveHamiltonian hΦV_shift p :=
      effectiveHamiltonian_eq_of_isCellConstant hΦV p (by
        have hfun : (fun y (q : E n) => (H₁_r ‖q‖ - W y) + a) = fun y q =>
          φs (2 * m) ‖q‖ - V y := by
          ext y q; dsimp only [H₁_r, W, a]; ring
        rw [← hfun]
        exact isCellConstant_effectiveHamiltonian hΦV_shift p)
    rw [h2, h1]
  rw [heq_H, hsplit, heq_Φ, ← max_add_add_right, ← max_add_add_right, zero_add, sub_add_cancel]
  simp only [a, R]
  ac_rfl

/-- Given evenness of `H̄ₘ₋₁`, proves both evenness of `k_{m-1}` and evenness of `H̄ₘ`. -/
private lemma radialWells_even_step {n m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ}
    {V : E n → ℝ} (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    (hV : Continuous V) (hVp : IsPeriodic V)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hHm1V : IsPeriodicCoerciveHamiltonian
      (fun y q => max (φ ‖q‖) (φs (2 * m - 2) ‖q‖) - V y))
    (hHm1_even : ∀ p, effectiveHamiltonian hHm1V (-p) = effectiveHamiltonian hHm1V p) :
    (∀ p, effectiveHamiltonian hHV (-p) = effectiveHamiltonian hHV p) ∧
      ∀ p k, IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k →
        IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) (-p) k := by
  have hm1 : 1 ≤ m := hφ.one_le
  have h2m_1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₀, hy₀⟩⟩ := exists_isMax_isMin_of_periodic_radial hV hVp
  have hodd_cont : ContinuousOn (φs (2 * m - 1)) (Ici 0) := by
    rw [h2m_1]; exact hφs.continuousOn_odd (m - 1) (by omega)
  have hodd_anti : StrictAntiOn (φs (2 * m - 1)) (Ici 0) := by
    rw [h2m_1]; exact hφs.strictAntiOn_odd (m - 1) (by omega)
  have hodd_lim : Tendsto (φs (2 * m - 1)) atTop atBot := by
    rw [h2m_1]; exact hφs.tendsto_odd (m - 1) (by omega)
  have hodd_cont_r : Continuous (fun q : E n => φs (2 * m - 1) ‖q‖) :=
    continuous_radial_of_continuousOn hodd_cont
  have hodd_qconc : QuasiconcaveOn ℝ Set.univ (fun q : E n => φs (2 * m - 1) ‖q‖) :=
    quasiconcaveOn_radial_of_antiOn hodd_anti.antitoneOn
  have hodd_lim_r : Tendsto (fun q : E n => φs (2 * m - 1) ‖q‖) (cocompact (E n)) atBot :=
    tendsto_radial_atBot hodd_lim
  have hK_cont : Continuous (fun q : E n => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖)) :=
    (continuous_radial_of_continuousOn hφ.continuousOn).min hodd_cont_r
  have hK_lim : Tendsto (fun q : E n => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖))
      (cocompact (E n)) atBot :=
    tendsto_atBot_mono (fun q => min_le_right _ _) hodd_lim_r
  have hK_even : ∀ p k, IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k →
      IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) (-p) k := by
    intro p k hk
    obtain ⟨c, hc, -⟩ := existsUnique_isCellConstant_of_antiCoercive hodd_cont_r hodd_lim_r
      hV hVp p
    have hc_neg : IsCellConstant (fun y q => φs (2 * m - 1) ‖q‖ - V y) (-p) c :=
      isCellConstant_neg_of_quasiconcave_even hodd_cont_r hodd_qconc (fun q => by simp)
        hodd_lim_r hV hVp hc
    obtain ⟨k', hk', -⟩ := existsUnique_isCellConstant_of_antiCoercive hK_cont hK_lim hV hVp (-p)
    have hk_val := radialWells_k_formula hφ hφs hV hVp hy₀ hy₁ hHm1V p hk hc
    have hk'_val := radialWells_k_formula hφ hφs hV hVp hy₀ hy₁ hHm1V (-p) hk' hc_neg
    have hk_eq : k' = k := by rw [hk'_val, hk_val, hHm1_even p]
    rwa [← hk_eq]
  have hΦV : IsPeriodicCoerciveHamiltonian (fun y q => φs (2 * m) ‖q‖ - V y) :=
    isPeriodicCoerciveHamiltonian_of_radial (hφs.continuousOn_even m le_rfl)
      (hφs.tendsto_even m le_rfl) hV hVp
  have hΦ_even : ∀ p, effectiveHamiltonian hΦV (-p) = effectiveHamiltonian hΦV p := fun p =>
    hΦV.effectiveHamiltonian_neg_of_quasiconvex
      (fun y => quasiconvexOn_sub_const_radial
        (quasiconvexOn_radial_of_monoOn (hφs.strictMonoOn_even m le_rfl).monotoneOn) (V y))
      (fun y q => by simp) p
  refine ⟨fun p => ?_, hK_even⟩
  obtain ⟨k, hk, -⟩ := existsUnique_isCellConstant_of_antiCoercive hK_cont hK_lim hV hVp p
  have hk_neg := hK_even p k hk
  have hp_eq := radialWells_H_formula hφ hφs hV hVp hy₀ hy₁ hHV hΦV p hk
  have hneg_eq := radialWells_H_formula hφ hφs hV hVp hy₀ hy₁ hHV hΦV (-p) hk_neg
  rw [hneg_eq, hp_eq, hΦ_even p]

/-- **Theorem 4.35, evenness (`chapter-periodic.tex`, lines 2090–2101)**: by induction on
`m = d + 1`, `H̄ₘ` and the cell constants of `min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y` are even. -/
lemma radialWells_even_aux {n : ℕ} :
    ∀ (d : ℕ) {s : ℕ → ℝ} {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ} {V : E n → ℝ},
      IsRadialWellProfile (d + 1) s φ → IsRadialWellBranches (d + 1) s φ φs →
      Continuous V → IsPeriodic V →
      ∀ (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y)),
        (∀ p, effectiveHamiltonian hHV (-p) = effectiveHamiltonian hHV p) ∧
          ∀ p k, IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * (d + 1) - 1) ‖q‖) - V y) p k →
            IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * (d + 1) - 1) ‖q‖) - V y) (-p) k := by
  intro d
  induction d with
  | zero =>
    intro s φ φs V hφ hφs hV hVp hHV
    have hhm1_eq : (fun y (q : E n) => max (φ ‖q‖) (φs (2 * 1 - 2) ‖q‖) - V y) =
        fun y q => φs 0 ‖q‖ - V y := by
      ext y q
      have h0 : 2 * 1 - 2 = 0 := rfl
      rw [h0, hφs.hm1_eq_even_on_Ici hφ (by rw [h0, hφ.s_zero]; exact norm_nonneg q)]
    have hΦ₀V : IsPeriodicCoerciveHamiltonian (fun y q => φs 0 ‖q‖ - V y) :=
      isPeriodicCoerciveHamiltonian_of_radial (hφs.continuousOn_even 0 (Nat.zero_le 1))
        (hφs.tendsto_even 0 (Nat.zero_le 1)) hV hVp
    have hHm1V : IsPeriodicCoerciveHamiltonian
        (fun y q => max (φ ‖q‖) (φs (2 * 1 - 2) ‖q‖) - V y) := by
      rwa [hhm1_eq]
    have hHm1_even : ∀ p, effectiveHamiltonian hHm1V (-p) = effectiveHamiltonian hHm1V p := by
      intro p
      have heq1 : effectiveHamiltonian hHm1V (-p) = effectiveHamiltonian hΦ₀V (-p) :=
        effectiveHamiltonian_eq_of_isCellConstant hHm1V (-p) (by
          rw [hhm1_eq]; exact isCellConstant_effectiveHamiltonian hΦ₀V (-p))
      have heq2 : effectiveHamiltonian hHm1V p = effectiveHamiltonian hΦ₀V p :=
        effectiveHamiltonian_eq_of_isCellConstant hHm1V p (by
          rw [hhm1_eq]; exact isCellConstant_effectiveHamiltonian hΦ₀V p)
      rw [heq1, heq2]
      exact hΦ₀V.effectiveHamiltonian_neg_of_quasiconvex
        (fun y => quasiconvexOn_sub_const_radial
          (quasiconvexOn_radial_of_monoOn (hφs.strictMonoOn_even 0 (Nat.zero_le 1)).monotoneOn)
          (V y))
        (fun y q => by simp) p
    exact radialWells_even_step hφ hφs hV hVp hHV hHm1V hHm1_even
  | succ d ih =>
    intro s φ φs V hφ hφs hV hVp hHV
    have hm2 : 2 ≤ d + 2 := by omega
    let φ_pred : ℝ → ℝ := fun r => max (φ r) (φs (2 * (d + 2) - 2) r)
    have hφ_pred : IsRadialWellProfile (d + 1) s φ_pred :=
      hφs.isRadialWellProfile_pred hm2 hφ
    have hφs_pred : IsRadialWellBranches (d + 1) s φ_pred φs :=
      hφs.isRadialWellBranches_pred hm2 hφ
    have hHm1V : IsPeriodicCoerciveHamiltonian
        (fun y q => φ_pred ‖q‖ - V y) :=
      isPeriodicCoerciveHamiltonian_of_radial hφ_pred.continuousOn hφ_pred.tendsto_atTop hV hVp
    have hHm1_even := (ih hφ_pred hφs_pred hV hVp hHm1V).1
    exact radialWells_even_step hφ hφs hV hVp hHV hHm1V hHm1_even

end PDEBase.HamiltonJacobi

end
