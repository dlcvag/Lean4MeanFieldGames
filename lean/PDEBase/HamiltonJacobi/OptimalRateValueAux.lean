/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.CauchyValue

/-!
# Lipschitz regularity of the Cauchy value function with Lipschitz data

For a continuous Lagrangian `L` with linear growth `K ‖v‖ - C ≤ L z v` and `L z v ≤ M` on unit
velocities, and a bounded `K`-Lipschitz initial value `u₀`, the Cauchy value function
`V(x, t) = cauchyValue L u₀ x t` is Lipschitz in time and in space, with constants that depend only
on `K`, `C` and `M`. This is the argument of `PDEBase.Control.CauchyValueZeroDataLipschitz`
(zero data), with the data `u₀` carried along.

## Main results

* `PDEBase.HamiltonJacobi.cauchyValue_lip_add_le`, `cauchyValue_lip_le_add`: one-sided time bounds.
* `PDEBase.HamiltonJacobi.cauchyValue_lip_bounds`: the two-sided time and space bounds.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral
open PDEBase.Control

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

section
variable {n : ℕ} {L : Eu n → Eu n → ℝ} {u₀ : Eu n → ℝ} {K C M M₀ : ℝ}

private lemma lb_of_growth (hK : 0 ≤ K) (hL_gr : ∀ z v, K * ‖v‖ - C ≤ L z v) :
    ∀ z v, -C ≤ L z v := fun z v => by
  have := hL_gr z v
  nlinarith [norm_nonneg v]

/-- Moving for an extra time `h` at the end, at rest: `V(x, t + h) ≤ V(x, t) + M h`. -/
theorem cauchyValue_lip_add_le (hK : 0 ≤ K)
    (hL_gr : ∀ z v, K * ‖v‖ - C ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M)
    (hu_lb : ∀ z, -M₀ ≤ u₀ z)
    (x : Eu n) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    cauchyValue L u₀ x (t + h) ≤ cauchyValue L u₀ x t + M * h := by
  have hL_lb := lb_of_growth hK hL_gr
  have hne : {r : ℝ | ∃ ω : ℝ → Eu n,
      CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω}.Nonempty :=
    ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
  have hsub : cauchyValue L u₀ x (t + h) - M * h ≤ cauchyValue L u₀ x t := by
    refine le_csInf hne ?_
    rintro r ⟨ω₁, hω₁, rfl⟩
    have hω₂ : CauchyAdmissible L x (t + h) 0 := cauchyAdmissible_zero L x (t + h)
    have hpath0 : path x (t + h) (0 : ℝ → Eu n) t = x := by
      simp [path]
    have hω₁' : CauchyAdmissible L (path x (t + h) 0 t) t ω₁ := by
      simpa [hpath0] using hω₁
    obtain ⟨hcat_adm, hcat_eq⟩ := cauchyAction_concat (u₀ := u₀) ht (by linarith) hω₂ hω₁'
    have hle := cauchyValue_le_action (u₀ := u₀) (m₀ := -M₀) hL_lb hu_lb (by linarith) hcat_adm
    rw [hcat_eq] at hle
    have hact_eq : cauchyAction L u₀ (path x (t + h) 0 t) t ω₁ =
        cauchyAction L u₀ x t ω₁ := by
      simp [hpath0]
    have hL₀_int : IntervalIntegrable
        (fun τ => L (path x (t + h) (0 : ℝ → Eu n) τ) 0) volume t (t + h) :=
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

/-- Dropping the first time `h`: `V(x, t) ≤ V(x, t + h) + C h`. -/
theorem cauchyValue_lip_le_add (hK : 0 ≤ K)
    (hL_gr : ∀ z v, K * ‖v‖ - C ≤ L z v)
    (hu_lb : ∀ z, -M₀ ≤ u₀ z) (hu_lip : ∀ x y, |u₀ x - u₀ y| ≤ K * ‖x - y‖)
    (x : Eu n) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    cauchyValue L u₀ x t ≤ cauchyValue L u₀ x (t + h) + C * h := by
  have hL_lb := lb_of_growth hK hL_gr
  have hne : {r : ℝ | ∃ ω : ℝ → Eu n,
      CauchyAdmissible L x (t + h) ω ∧ r = cauchyAction L u₀ x (t + h) ω}.Nonempty :=
    ⟨_, 0, cauchyAdmissible_zero L x (t + h), rfl⟩
  have hsub : cauchyValue L u₀ x t - C * h ≤ cauchyValue L u₀ x (t + h) := by
    refine le_csInf hne ?_
    rintro r ⟨ω, hω, rfl⟩
    let ω' : ℝ → Eu n := fun r => ω (r + h)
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
    have hle := cauchyValue_le_action (u₀ := u₀) (m₀ := -M₀) hL_lb hu_lb ht hω'_adm
    have hadj := intervalIntegral.integral_add_adjacent_intervals hL_0h
      (by simpa [zero_add] using hL_ht)
    -- the displacement over the first time `h`
    have hω0h : IntervalIntegrable ω volume 0 h :=
      hω.1.mono_set (by
        rw [uIcc_of_le hh, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc le_rfl (by linarith))
    have hω_hT : IntervalIntegrable ω volume h (t + h) :=
      hω.1.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc hh le_rfl)
    have hω_Th : IntervalIntegrable ω volume (t + h) h := hω_hT.symm
    have hω_T0 : IntervalIntegrable ω volume (t + h) 0 := hω.1.symm
    have hdisp : path x (t + h) ω h - path x (t + h) ω 0 = ∫ σ in (0 : ℝ)..h, ω σ := by
      unfold path
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hω_Th hω_T0]
    have hnorm : ‖path x (t + h) ω h - path x (t + h) ω 0‖ ≤ ∫ σ in (0 : ℝ)..h, ‖ω σ‖ := by
      rw [hdisp]
      exact intervalIntegral.norm_integral_le_integral_norm hh
    have hlow : K * (∫ σ in (0 : ℝ)..h, ‖ω σ‖) - C * h ≤
        ∫ τ in (0 : ℝ)..h, L (path x (t + h) ω τ) (ω τ) := by
      have hm := intervalIntegral.integral_mono_on hh
        ((hω0h.norm).const_mul K |>.sub intervalIntegrable_const) hL_0h
        fun τ _ => hL_gr _ _
      have e : (∫ τ in (0 : ℝ)..h, (K * ‖ω τ‖ - C)) =
          K * (∫ σ in (0 : ℝ)..h, ‖ω σ‖) - C * h := by
        rw [intervalIntegral.integral_sub ((hω0h.norm).const_mul K) intervalIntegrable_const,
          intervalIntegral.integral_const_mul]
        simp [mul_comm]
      rwa [e] at hm
    have hu_step : u₀ (path x (t + h) ω h) ≤ u₀ (path x (t + h) ω 0) +
        K * ∫ σ in (0 : ℝ)..h, ‖ω σ‖ := by
      have h1 := hu_lip (path x (t + h) ω h) (path x (t + h) ω 0)
      have h2 : K * ‖path x (t + h) ω h - path x (t + h) ω 0‖ ≤
          K * ∫ σ in (0 : ℝ)..h, ‖ω σ‖ := mul_le_mul_of_nonneg_left hnorm hK
      linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    have hshift_int : (∫ τ in h..(t + h), L (path x (t + h) ω τ) (ω τ)) =
        ∫ τ in (0 : ℝ)..t, L (path x t ω' τ) (ω' τ) := by
      have hs : (∫ τ in (0 : ℝ)..t, L (path x t ω' τ) (ω' τ)) =
          ∫ τ in (0 + h)..(t + h), L (path x (t + h) ω τ) (ω τ) := by
        simp_rw [hpath_shift, ω']
        exact intervalIntegral.integral_comp_add_right
          (fun τ => L (path x (t + h) ω τ) (ω τ)) h
      simpa [zero_add] using hs.symm
    have hact' : cauchyAction L u₀ x t ω' =
        (∫ τ in (0 : ℝ)..t, L (path x t ω' τ) (ω' τ)) + u₀ (path x (t + h) ω h) := by
      have := hpath_shift 0
      rw [zero_add] at this
      simp [cauchyAction, this]
    have hact : cauchyAction L u₀ x (t + h) ω =
        (∫ τ in (0 : ℝ)..h, L (path x (t + h) ω τ) (ω τ)) +
          (∫ τ in h..(t + h), L (path x (t + h) ω τ) (ω τ)) + u₀ (path x (t + h) ω 0) := by
      simp [cauchyAction, hadj]
    rw [hact, hshift_int]
    rw [hact'] at hle
    linarith
  linarith

private lemma cauchyAdmissible_const_of_continuous'
    (hL_cont : Continuous (Function.uncurry L)) (x v : Eu n) (t : ℝ) :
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

/-- The one-sided space estimate `V(x, t) - V(y, t) ≤ (K + max M 0 + C) ‖x - y‖`. -/
theorem cauchyValue_lip_space_le (hL_cont : Continuous (Function.uncurry L)) (hK : 0 ≤ K)
    (hL_gr : ∀ z v, K * ‖v‖ - C ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M)
    (hu_lb : ∀ z, -M₀ ≤ u₀ z) (hu_lip : ∀ x y, |u₀ x - u₀ y| ≤ K * ‖x - y‖)
    (hC : 0 ≤ C) (x y : Eu n) {t : ℝ} (ht : 0 ≤ t) :
    cauchyValue L u₀ x t - cauchyValue L u₀ y t ≤ (K + max M 0 + C) * ‖x - y‖ := by
  have hL_lb := lb_of_growth hK hL_gr
  have hMp : M ≤ max M 0 := le_max_left _ _
  have hMp0 : 0 ≤ max M 0 := le_max_right _ _
  set δ : ℝ := ‖x - y‖ with hδ
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hδ0 | hδpos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hδ0.symm)
    subst hxy
    rw [sub_self]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · rcases le_or_gt δ t with hδt | htδ
    · let v : Eu n := δ⁻¹ • (x - y)
      have hv_norm : ‖v‖ = 1 := by
        simp [v, δ, norm_smul, inv_mul_cancel₀ hδpos.ne']
      let ω₂ : ℝ → Eu n := fun _ => v
      have hω₂ : CauchyAdmissible L x t ω₂ := cauchyAdmissible_const_of_continuous' hL_cont x v t
      have hpath_s : path x t ω₂ (t - δ) = y := by
        simp only [path, ω₂, intervalIntegral.integral_const, sub_sub_cancel_left]
        have hsm : (-δ) • v = -(x - y) := by
          dsimp only [v]
          rw [smul_smul, neg_mul, mul_inv_cancel₀ hδpos.ne', neg_one_smul]
        rw [hsm]
        abel
      have hs_nn : 0 ≤ t - δ := sub_nonneg.mpr hδt
      have hne_s : {r : ℝ | ∃ ω₁ : ℝ → Eu n,
          CauchyAdmissible L y (t - δ) ω₁ ∧
          r = cauchyAction L u₀ y (t - δ) ω₁}.Nonempty :=
        ⟨_, 0, cauchyAdmissible_zero L y (t - δ), rfl⟩
      have hL₂_int : IntervalIntegrable (fun τ => L (path x t ω₂ τ) (ω₂ τ)) volume (t - δ) t :=
        hω₂.2.mono_set (by
          rw [uIcc_of_le (sub_le_self t hδpos.le), uIcc_of_le ht]
          exact Icc_subset_Icc hs_nn le_rfl)
      have hcost_ub : (∫ τ in (t - δ)..t, L (path x t ω₂ τ) (ω₂ τ)) ≤ M * δ := by
        have hm := intervalIntegral.integral_mono_on (sub_le_self t hδpos.le) hL₂_int
          intervalIntegrable_const fun τ _ => hL_ub _ (ω₂ τ) (by simp [ω₂, hv_norm])
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
      have hle_sum : cauchyValue L u₀ x t - M * δ ≤ cauchyValue L u₀ y (t - δ) := by
        refine le_csInf hne_s ?_
        rintro r ⟨ω₁, hω₁, rfl⟩
        have hω₁' : CauchyAdmissible L (path x t ω₂ (t - δ)) (t - δ) ω₁ := by
          simpa [hpath_s] using hω₁
        obtain ⟨hcat_adm, hcat_eq⟩ := cauchyAction_concat (u₀ := u₀) hs_nn
          (sub_le_self t hδpos.le) hω₂ hω₁'
        have hle := cauchyValue_le_action (u₀ := u₀) (m₀ := -M₀) hL_lb hu_lb ht hcat_adm
        rw [hcat_eq] at hle
        simp only [hpath_s] at hle
        linarith
      have hyt := cauchyValue_lip_le_add (L := L) (u₀ := u₀) hK hL_gr hu_lb hu_lip y hs_nn hδpos.le
      rw [sub_add_cancel] at hyt
      nlinarith
    · have h1 := cauchyValue_lip_add_le hK hL_gr hL_ub hu_lb x (le_refl (0 : ℝ)) ht
      have h2 := cauchyValue_lip_le_add (L := L) (u₀ := u₀) hK hL_gr hu_lb hu_lip y
        (le_refl (0 : ℝ)) ht
      rw [zero_add, cauchyValue_zero] at h1 h2
      have h3 := hu_lip x y
      have h4 : (max M 0 + C) * t ≤ (max M 0 + C) * δ :=
        mul_le_mul_of_nonneg_left htδ.le (by linarith)
      nlinarith [(abs_le.mp h3).2, mul_nonneg hMp0 ht, mul_le_mul_of_nonneg_right hMp ht]

/-- **Regularity of the value function with Lipschitz data**: `V` is Lipschitz in space with
constant `K + max M 0 + C` and in time with constant `max M 0 + C`. -/
theorem cauchyValue_lip_bounds (hL_cont : Continuous (Function.uncurry L)) (hK : 0 ≤ K)
    (hL_gr : ∀ z v, K * ‖v‖ - C ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M)
    (hu_lb : ∀ z, -M₀ ≤ u₀ z) (hu_lip : ∀ x y, |u₀ x - u₀ y| ≤ K * ‖x - y‖)
    (hC : 0 ≤ C) :
    (∀ x y t, 0 ≤ t → |cauchyValue L u₀ x t - cauchyValue L u₀ y t| ≤
      (K + max M 0 + C) * ‖x - y‖) ∧
    (∀ x s t, 0 ≤ s → 0 ≤ t → |cauchyValue L u₀ x t - cauchyValue L u₀ x s| ≤
      (max M 0 + C) * |t - s|) := by
  have hMp : M ≤ max M 0 := le_max_left _ _
  have hMp0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨fun x y t ht => ?_, fun x s t hs ht => ?_⟩
  · have h1 := cauchyValue_lip_space_le hL_cont hK hL_gr hL_ub hu_lb hu_lip hC x y ht
    have h2 := cauchyValue_lip_space_le hL_cont hK hL_gr hL_ub hu_lb hu_lip hC y x ht
    rw [norm_sub_rev] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        |cauchyValue L u₀ x b - cauchyValue L u₀ x a| ≤ (max M 0 + C) * |b - a| := by
      intro a b ha hab
      have hh : 0 ≤ b - a := sub_nonneg.mpr hab
      have h1 := cauchyValue_lip_add_le hK hL_gr hL_ub hu_lb x ha hh
      have h2 := cauchyValue_lip_le_add (L := L) (u₀ := u₀) hK hL_gr hu_lb hu_lip x ha hh
      rw [add_sub_cancel] at h1 h2
      rw [abs_of_nonneg hh, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hMp hh, mul_nonneg hMp0 hh]
    rcases le_total s t with hst | hts
    · exact key s t hs hst
    · have := key t s ht hts
      rw [abs_sub_comm, abs_sub_comm t s]
      exact this

end

end PDEBase.HamiltonJacobi

end
