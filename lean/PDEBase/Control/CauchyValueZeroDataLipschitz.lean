/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.CauchyValue

/-!
# Lipschitz Regularity of the Cauchy Value Function with Zero Initial Data

No printed source as a standalone lemma: this regularity is used implicitly when feeding the
zero-data Cauchy value function into Theorem 4.12 inside the proof of Theorem 4.16 in Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, lines 1034–1047).

For a continuous Lagrangian `L : ℝⁿ × ℝⁿ → ℝ` bounded below by `cL` and bounded above by `M` on
velocities with `‖v‖ ≤ 1`, the zero-initial-data Cauchy value function
`u(x, t) = cauchyValue L (fun _ => 0) x t` is globally Lipschitz on `ℝⁿ × [0, ∞)` and satisfies
`|u(x, t)| ≤ K * t`. As a corollary, `(t, x) ↦ u(x, t)` is continuous and bounded on `[0, T] × ℝⁿ`
for every `T : ℝ`.

## Main declarations

* `PDEBase.Control.cauchyValue_zeroData_lipschitz`: time, growth, and spatial Lipschitz bounds.
* `PDEBase.Control.cauchyValue_zeroData_continuousOn_isBounded`: joint continuity and boundedness
  on `[0, T] × ℝⁿ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

noncomputable section

namespace PDEBase.Control

private lemma cauchyAdmissible_const_of_continuous {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_cont : Continuous (Function.uncurry L))
    (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    CauchyAdmissible L x t (fun _ => v) := by
  refine ⟨intervalIntegrable_const, ?_⟩
  have hpath : ∀ r : ℝ, path x t (fun _ => v) r = x + (r - t) • v := fun r => by
    simp [path]
  have hpath_cont : Continuous fun r : ℝ => path x t (fun _ => v) r := by
    simp_rw [hpath]
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hL_r_cont : Continuous fun r : ℝ => L (path x t (fun _ => v) r) v :=
    hL_cont.comp (hpath_cont.prodMk continuous_const)
  exact hL_r_cont.intervalIntegrable 0 t

private lemma cauchyValue_zeroData_add_le {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {cL M : ℝ} (hL_lb : ∀ z v, cL ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    cauchyValue L (fun _ => 0) x (t + h) ≤ cauchyValue L (fun _ => 0) x t + M * h := by
  have hne : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x t ω ∧ r = cauchyAction L (fun _ => 0) x t ω}.Nonempty :=
    ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
  have hsub : cauchyValue L (fun _ => 0) x (t + h) - M * h ≤
      cauchyValue L (fun _ => 0) x t := by
    refine le_csInf hne ?_
    rintro r ⟨ω₁, hω₁, rfl⟩
    have hω₂ : CauchyAdmissible L x (t + h) 0 := cauchyAdmissible_zero L x (t + h)
    have hpath0 : path x (t + h) (0 : ℝ → EuclideanSpace ℝ (Fin n)) t = x := by
      simp [path]
    have hω₁' : CauchyAdmissible L (path x (t + h) 0 t) t ω₁ := by
      simpa [hpath0] using hω₁
    obtain ⟨hcat_adm, hcat_eq⟩ := cauchyAction_concat (u₀ := fun _ => 0) ht (by linarith) hω₂ hω₁'
    have hle := cauchyValue_le_action (u₀ := fun _ => (0 : ℝ)) (m₀ := (0 : ℝ)) hL_lb
      (fun _ => le_rfl) (by linarith) hcat_adm
    rw [hcat_eq] at hle
    have hact_eq : cauchyAction L (fun _ => 0) (path x (t + h) 0 t) t ω₁ =
        cauchyAction L (fun _ => 0) x t ω₁ := by
      simp [hpath0]
    have hL₀_int : IntervalIntegrable
        (fun τ => L (path x (t + h) (0 : ℝ → EuclideanSpace ℝ (Fin n)) τ) 0) volume t (t + h) :=
      hω₂.2.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc ht le_rfl)
    have hzero_ub : (∫ τ in t..(t + h), L (path x (t + h) 0 τ) 0) ≤ M * h := by
      have hm := intervalIntegral.integral_mono_on (by linarith) hL₀_int intervalIntegrable_const
        fun τ _ => hL_ub _ 0 (by simp)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
    rw [hact_eq] at hle
    simp only [Pi.zero_apply] at hle
    linarith
  linarith

private lemma cauchyValue_zeroData_le_add {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {cL : ℝ} (hL_lb : ∀ z v, cL ≤ L z v)
    (x : EuclideanSpace ℝ (Fin n)) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    cauchyValue L (fun _ => 0) x t ≤ cauchyValue L (fun _ => 0) x (t + h) - cL * h := by
  have hne : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x (t + h) ω ∧ r = cauchyAction L (fun _ => 0) x (t + h) ω}.Nonempty :=
    ⟨_, 0, cauchyAdmissible_zero L x (t + h), rfl⟩
  have hsub : cauchyValue L (fun _ => 0) x t + cL * h ≤
      cauchyValue L (fun _ => 0) x (t + h) := by
    refine le_csInf hne ?_
    rintro r ⟨ω, hω, rfl⟩
    let ω' : ℝ → EuclideanSpace ℝ (Fin n) := fun r => ω (r + h)
    have hpath_shift : ∀ r : ℝ, path x t ω' r = path x (t + h) ω (r + h) := fun r => by
      simp only [path, ω', intervalIntegral.integral_comp_add_right ω h]
    have hω_sub : IntervalIntegrable ω volume (0 + h) (t + h) :=
      hω.1.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) le_rfl)
    have hω'_int : IntervalIntegrable ω' volume 0 t :=
      (IntervalIntegrable.comp_add_right_iff (c := h)).mpr hω_sub
    have hL_0h : IntervalIntegrable (fun τ => L (path x (t + h) ω τ) (ω τ)) volume 0 h :=
      hω.2.mono_set (by
        rw [uIcc_of_le hh, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc le_rfl (by linarith))
    have hL_ht : IntervalIntegrable (fun τ => L (path x (t + h) ω τ) (ω τ)) volume (0 + h)
        (t + h) :=
      hω.2.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) le_rfl)
    have hL'_int : IntervalIntegrable (fun τ => L (path x t ω' τ) (ω' τ)) volume 0 t := by
      have htmp : IntervalIntegrable
          (fun τ => L (path x (t + h) ω (τ + h)) (ω (τ + h))) volume 0 t :=
        (IntervalIntegrable.comp_add_right_iff (c := h)).mpr hL_ht
      simpa only [hpath_shift, ω'] using htmp
    have hω'_adm : CauchyAdmissible L x t ω' := ⟨hω'_int, hL'_int⟩
    have hle := cauchyValue_le_action (u₀ := fun _ => (0 : ℝ)) (m₀ := (0 : ℝ)) hL_lb
      (fun _ => le_rfl) ht hω'_adm
    have hadj := intervalIntegral.integral_add_adjacent_intervals hL_0h
      (by simpa [zero_add] using hL_ht)
    have hlow : cL * h ≤ ∫ τ in (0 : ℝ)..h, L (path x (t + h) ω τ) (ω τ) := by
      have hm := intervalIntegral.integral_mono_on hh intervalIntegrable_const hL_0h
        fun τ _ => hL_lb _ _
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
    have hshift_int : (∫ τ in h..(t + h), L (path x (t + h) ω τ) (ω τ)) =
        ∫ τ in (0 : ℝ)..t, L (path x t ω' τ) (ω' τ) := by
      have hs : (∫ τ in (0 : ℝ)..t, L (path x t ω' τ) (ω' τ)) =
          ∫ τ in (0 + h)..(t + h), L (path x (t + h) ω τ) (ω τ) := by
        simp_rw [hpath_shift, ω']
        exact intervalIntegral.integral_comp_add_right
          (fun τ => L (path x (t + h) ω τ) (ω τ)) h
      simpa [zero_add] using hs.symm
    have hact' : cauchyAction L (fun _ => 0) x t ω' =
        ∫ τ in (0 : ℝ)..t, L (path x t ω' τ) (ω' τ) := by
      simp [cauchyAction]
    have hact : cauchyAction L (fun _ => 0) x (t + h) ω =
        (∫ τ in (0 : ℝ)..h, L (path x (t + h) ω τ) (ω τ)) +
          ∫ τ in h..(t + h), L (path x (t + h) ω τ) (ω τ) := by
      simp [cauchyAction, hadj]
    rw [hact, hshift_int, ← hact']
    linarith
  linarith

private lemma cauchyValue_zeroData_time_lip {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {cL M : ℝ} (hL_lb : ∀ z v, cL ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M) :
    let C₁ := max (max M (-cL)) 0
    (∀ x s t, 0 ≤ s → 0 ≤ t →
      |cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) x s| ≤ C₁ * |t - s|) ∧
    (∀ x t, 0 ≤ t → |cauchyValue L (fun _ => 0) x t| ≤ C₁ * t) := by
  intro C₁
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hM_le : M ≤ C₁ := (le_max_left M (-cL)).trans (le_max_left _ _)
  have hnegcL_le : -cL ≤ C₁ := (le_max_right M (-cL)).trans (le_max_left _ _)
  have htime : ∀ x s t, 0 ≤ s → 0 ≤ t →
      |cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) x s| ≤ C₁ * |t - s| := by
    intro x s t hs ht
    rcases le_total s t with hst | hts
    · set h := t - s with hh_def
      have hh : 0 ≤ h := sub_nonneg.mpr hst
      have hsh : s + h = t := by simp [h]
      have h1 := cauchyValue_zeroData_add_le hL_lb hL_ub x hs hh
      have h2 := cauchyValue_zeroData_le_add hL_lb x hs hh
      rw [hsh] at h1 h2
      rw [abs_of_nonneg hh, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    · set h := s - t with hh_def
      have hh : 0 ≤ h := sub_nonneg.mpr hts
      have hth : t + h = s := by simp [h]
      have h1 := cauchyValue_zeroData_add_le hL_lb hL_ub x ht hh
      have h2 := cauchyValue_zeroData_le_add hL_lb x ht hh
      rw [hth] at h1 h2
      have habs : |t - s| = h := by rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      rw [habs, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨htime, fun x t ht => ?_⟩
  have h := htime x 0 t le_rfl ht
  simpa [cauchyValue_zero, sub_zero, abs_of_nonneg ht] using h

private lemma cauchyValue_zeroData_space_le {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_cont : Continuous (Function.uncurry L)) {cL M : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M)
    (x y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) y t ≤
      2 * max (max M (-cL)) 0 * ‖x - y‖ := by
  let C₁ : ℝ := max (max M (-cL)) 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hM_le : M ≤ C₁ := (le_max_left M (-cL)).trans (le_max_left _ _)
  obtain ⟨htime, hbd⟩ := cauchyValue_zeroData_time_lip hL_lb hL_ub
  let δ : ℝ := ‖x - y‖
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hδ0 | hδpos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hδ0.symm)
    subst hxy
    simp
  · rcases le_or_gt δ t with hδt | htδ
    · let v : EuclideanSpace ℝ (Fin n) := δ⁻¹ • (x - y)
      have hv_norm : ‖v‖ = 1 := by
        simp [v, δ, norm_smul, inv_mul_cancel₀ hδpos.ne']
      let ω₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun _ => v
      have hω₂ : CauchyAdmissible L x t ω₂ := cauchyAdmissible_const_of_continuous hL_cont x v t
      have hpath_s : path x t ω₂ (t - δ) = y := by
        simp only [path, ω₂, intervalIntegral.integral_const, sub_sub_cancel_left]
        have hsm : (-δ) • v = -(x - y) := by
          dsimp only [v]
          rw [smul_smul, neg_mul, mul_inv_cancel₀ hδpos.ne', neg_one_smul]
        rw [hsm]
        abel
      have hs_nn : 0 ≤ t - δ := sub_nonneg.mpr hδt
      have hne_s : {r : ℝ | ∃ ω₁ : ℝ → EuclideanSpace ℝ (Fin n),
          CauchyAdmissible L y (t - δ) ω₁ ∧
          r = cauchyAction L (fun _ => 0) y (t - δ) ω₁}.Nonempty :=
        ⟨_, 0, cauchyAdmissible_zero L y (t - δ), rfl⟩
      have hL₂_int : IntervalIntegrable (fun τ => L (path x t ω₂ τ) (ω₂ τ)) volume (t - δ) t :=
        hω₂.2.mono_set (by
          rw [uIcc_of_le (sub_le_self t hδpos.le), uIcc_of_le ht]
          exact Icc_subset_Icc hs_nn le_rfl)
      have hcost_ub : (∫ τ in (t - δ)..t, L (path x t ω₂ τ) (ω₂ τ)) ≤ M * δ := by
        have hm := intervalIntegral.integral_mono_on (sub_le_self t hδpos.le) hL₂_int
          intervalIntegrable_const fun τ _ => hL_ub _ (ω₂ τ) (by simp [ω₂, hv_norm])
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
      have hle_sum : cauchyValue L (fun _ => 0) x t - M * δ ≤
          cauchyValue L (fun _ => 0) y (t - δ) := by
        refine le_csInf hne_s ?_
        rintro r ⟨ω₁, hω₁, rfl⟩
        have hω₁' : CauchyAdmissible L (path x t ω₂ (t - δ)) (t - δ) ω₁ := by
          simpa [hpath_s] using hω₁
        obtain ⟨hcat_adm, hcat_eq⟩ := cauchyAction_concat (u₀ := fun _ => 0) hs_nn
          (sub_le_self t hδpos.le) hω₂ hω₁'
        have hle := cauchyValue_le_action (u₀ := fun _ => (0 : ℝ)) (m₀ := (0 : ℝ)) hL_lb
          (fun _ => le_rfl) ht hcat_adm
        rw [hcat_eq] at hle
        simp only [hpath_s] at hle
        linarith
      have hyt := htime y (t - δ) t hs_nn ht
      have habs : |t - (t - δ)| = δ := by
        rw [sub_sub_cancel, abs_of_pos hδpos]
      rw [habs] at hyt
      have hy_diff : cauchyValue L (fun _ => 0) y (t - δ) - cauchyValue L (fun _ => 0) y t ≤
          C₁ * δ := (abs_le.mp (by rw [abs_sub_comm]; exact hyt)).2
      change cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) y t ≤ 2 * C₁ * δ
      nlinarith
    · have hx_bd := hbd x t ht
      have hy_bd := hbd y t ht
      have hx_le : cauchyValue L (fun _ => 0) x t ≤ C₁ * t := (abs_le.mp hx_bd).2
      have hy_le : -cauchyValue L (fun _ => 0) y t ≤ C₁ * t := by
        linarith [(abs_le.mp hy_bd).1]
      have ht_le : C₁ * t ≤ C₁ * δ := mul_le_mul_of_nonneg_left htδ.le hC₁_nn
      change cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) y t ≤ 2 * C₁ * δ
      linarith

/-- For a continuous Lagrangian `L` bounded below by `cL` and bounded above by `M` on velocities
with `‖v‖ ≤ 1`, the Cauchy value function with zero initial data satisfies global Lipschitz
bounds in `(t, x)` and linear growth in `t ≥ 0`. (No printed source; used implicitly in the proof
of Theorem 4.16 in Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-periodic.tex`, lines 1034–1047.) -/
theorem cauchyValue_zeroData_lipschitz {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_cont : Continuous (Function.uncurry L)) {cL M : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x t, 0 ≤ t → |cauchyValue L (fun _ => 0) x t| ≤ K * t) ∧
      (∀ x s t, 0 ≤ s → 0 ≤ t →
        |cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) x s| ≤ K * |t - s|) ∧
      (∀ x y t, 0 ≤ t →
        |cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) y t| ≤ K * ‖x - y‖) := by
  let C₁ : ℝ := max (max M (-cL)) 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  obtain ⟨htime, hbd⟩ := cauchyValue_zeroData_time_lip hL_lb hL_ub
  refine ⟨2 * C₁, by linarith, ?_, ?_, ?_⟩
  · intro x t ht
    exact (hbd x t ht).trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  · intro x s t hs ht
    exact (htime x s t hs ht).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x y t ht
    have hxy := cauchyValue_zeroData_space_le hL_cont hL_lb hL_ub x y ht
    have hyx := cauchyValue_zeroData_space_le hL_cont hL_lb hL_ub y x ht
    rw [norm_sub_rev] at hyx
    rw [abs_le]
    exact ⟨by linarith, hxy⟩

/-- Under the hypotheses of `cauchyValue_zeroData_lipschitz`, `(t, x) ↦ cauchyValue L 0 x t` is
continuous and bounded on `[0, T] × ℝⁿ` for every `T : ℝ`. (No printed source; supplies the
hypotheses `hw_cont` and `hw_bdd` needed to apply Theorem 4.12 in the proof of Theorem 4.16.) -/
theorem cauchyValue_zeroData_continuousOn_isBounded {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_cont : Continuous (Function.uncurry L)) {cL M : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M) (T : ℝ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => cauchyValue L (fun _ => 0) q.2 q.1)
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      Bornology.IsBounded
        ((fun q : ℝ × EuclideanSpace ℝ (Fin n) => cauchyValue L (fun _ => 0) q.2 q.1) ''
          (Set.Icc 0 T ×ˢ Set.univ)) := by
  obtain ⟨K, hK_nn, hbd, htime, hspace⟩ := cauchyValue_zeroData_lipschitz hL_cont hL_lb hL_ub
  constructor
  · rw [Metric.continuousOn_iff]
    intro p hp ε hε
    refine ⟨ε / (2 * K + 1), by positivity, fun q hq hqp => ?_⟩
    have h1 := htime q.2 p.1 q.1 hp.1.1 hq.1.1
    have h2 := hspace q.2 p.2 p.1 hp.1.1
    have hdt : |q.1 - p.1| ≤ dist q p := by
      rw [← Real.dist_eq]
      exact le_max_left (dist q.1 p.1) (dist q.2 p.2)
    have hdx : ‖q.2 - p.2‖ ≤ dist q p := by
      rw [← dist_eq_norm]
      exact le_max_right (dist q.1 p.1) (dist q.2 p.2)
    have hdist : dist (cauchyValue L (fun _ => 0) q.2 q.1)
        (cauchyValue L (fun _ => 0) p.2 p.1) ≤ (2 * K + 1) * dist q p := by
      rw [Real.dist_eq]
      calc |cauchyValue L (fun _ => 0) q.2 q.1 - cauchyValue L (fun _ => 0) p.2 p.1|
          ≤ |cauchyValue L (fun _ => 0) q.2 q.1 - cauchyValue L (fun _ => 0) q.2 p.1| +
              |cauchyValue L (fun _ => 0) q.2 p.1 - cauchyValue L (fun _ => 0) p.2 p.1| :=
            abs_sub_le _ _ _
        _ ≤ K * |q.1 - p.1| + K * ‖q.2 - p.2‖ := add_le_add h1 h2
        _ ≤ K * dist q p + K * dist q p :=
            add_le_add (mul_le_mul_of_nonneg_left hdt hK_nn) (mul_le_mul_of_nonneg_left hdx hK_nn)
        _ = (2 * K) * dist q p := by ring
        _ ≤ (2 * K + 1) * dist q p :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have hmul : (2 * K + 1) * dist q p < (2 * K + 1) * (ε / (2 * K + 1)) :=
      mul_lt_mul_of_pos_left hqp (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    exact lt_of_le_of_lt hdist hmul
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨K * max T 0, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq0 : 0 ≤ q.1 := hq.1.1
    have hqT : q.1 ≤ max T 0 := hq.1.2.trans (le_max_left T 0)
    rw [Real.norm_eq_abs]
    exact (hbd q.2 q.1 hq0).trans (mul_le_mul_of_nonneg_left hqT hK_nn)

end PDEBase.Control

end
