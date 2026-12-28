/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.BumpKernel
import PDEBase.Control.CauchyValue
import PDEBase.Control.PeriodicActionCompactness
import PDEBase.Spec.Control.LaxOleinikSemigroup

/-!
# The Lax–Oleinik Semigroup of a Periodic Tonelli Lagrangian

This file formalizes Definition 7.3 (`chapter-weakkam.tex`, lines 161–168) and Lemma 7.4
(`chapter-weakkam.tex`, lines 178–192) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, together with the sup-norm contraction property used to prove uniform convergence
as `t → 0⁺` and uniform continuity in time.

## Conventions

* We define `laxOleinikSemigroup L t u₀ x := cauchyValue L u₀ x t` (`PDEBase.Control.CauchyValue`),
  which is the infimum over absolutely continuous curves (`L¹` velocities with integrable
  Lagrangian along the curve) on `[0, t]` ending at `x`.
* Following `PDEBase.Control.PeriodicActionCompactness`, `L` satisfies `IsPeriodicTonelli L θ`,
  `u₀ : ℝⁿ → ℝ` is `ℤⁿ`-periodic (`AnalysisBase.Domains.IsPeriodic u₀`), and curves run in `ℝⁿ`.
* The book states Lemma 7.4 without proof (appealing to Cauchy problem viscosity theory). Here
  every property is proved directly from `cauchyValue`, `cauchyValue_dpp`, `IsPeriodicTonelli`,
  and mollification with `AnalysisBase.Lp.BumpKernel`.

## Main declarations

* `PDEBase.Control.laxOleinikSemigroup`: Definition 7.3, in
  `PDEBase.Spec.Control.LaxOleinikSemigroup`.
* `PDEBase.Control.laxOleinikSemigroup_zero`: `T_0⁻ u₀ x = u₀ x`.
* `PDEBase.Control.laxOleinikSemigroup_isPeriodic`: `ℤⁿ`-periodicity of `T_t⁻ u₀`.
* `PDEBase.Control.laxOleinikSemigroup_continuous`: continuity of `x ↦ T_t⁻ u₀ x`.
* `PDEBase.Control.laxOleinikSemigroup_add`: semigroup property `T_{t+s}⁻ = T_t⁻ ∘ T_s⁻`
  (Lemma 7.4).
* `PDEBase.Control.laxOleinikSemigroup_mono`: monotonicity (Lemma 7.4).
* `PDEBase.Control.laxOleinikSemigroup_add_const`: commutation with constants (Lemma 7.4).
* `PDEBase.Control.laxOleinikSemigroup_iSup_abs_sub_le`: sup-norm contraction.
* `PDEBase.Control.laxOleinikSemigroup_tendstoUniformly_zero`: `T_t⁻ v → v` uniformly as `t → 0⁺`
  (Lemma 7.4).
* `PDEBase.Control.laxOleinikSemigroup_uniformContinuous_time`: uniform continuity of `t ↦ T_t⁻ v`
  on `[0, ∞)` in the uniform norm (Lemma 7.4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral AnalysisBase.Lp
open scoped NNReal Convolution

noncomputable section

namespace PDEBase.Control

/-! ### Definition 7.3 -/

/-! `laxOleinikSemigroup` (Definition 7.3) is in `PDEBase.Spec.Control.LaxOleinikSemigroup`. -/

/-- At `t = 0`, `T_0⁻ u₀ = u₀`. -/
theorem laxOleinikSemigroup_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L 0 u₀ x = u₀ x :=
  cauchyValue_zero L u₀ x

/-! ### Periodicity (Definition 7.3) -/

/-- **Periodicity of `T_t⁻ u₀`** (Tran, `chapter-weakkam.tex`, Definition 7.3, lines 161–168):
if `L` is periodic Tonelli and `u₀` is `ℤⁿ`-periodic, then `laxOleinikSemigroup L t u₀` is
`ℤⁿ`-periodic. -/
theorem laxOleinikSemigroup_isPeriodic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) (t : ℝ) :
    AnalysisBase.Domains.IsPeriodic (laxOleinikSemigroup L t u₀) := by
  intro k x
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (k i : ℝ))
  have hpath_shift : ∀ (ω : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ),
      path (x + z) t ω r = path x t ω r + z := fun ω r => by
    unfold path
    abel
  have hL_shift : ∀ (ω : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ),
      L (path (x + z) t ω r) (ω r) = L (path x t ω r) (ω r) := fun ω r => by
    rw [hpath_shift]
    exact hL.periodic (ω r) k (path x t ω r)
  have hu₀_shift : ∀ (ω : ℝ → EuclideanSpace ℝ (Fin n)),
      u₀ (path (x + z) t ω 0) = u₀ (path x t ω 0) := fun ω => by
    rw [hpath_shift]
    exact hu₀_per k (path x t ω 0)
  have hset : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L (x + z) t ω ∧ r = cauchyAction L u₀ (x + z) t ω} =
      {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨ω, hω, rfl⟩ <;> refine ⟨ω, ?_, ?_⟩
    · exact ⟨hω.1, by simpa only [hL_shift] using hω.2⟩
    · simp only [cauchyAction, hL_shift, hu₀_shift]
    · exact ⟨hω.1, by simpa only [← hL_shift] using hω.2⟩
    · simp only [cauchyAction, hL_shift, hu₀_shift]
  change cauchyValue L u₀ (x + z) t = cauchyValue L u₀ x t
  unfold cauchyValue
  rw [hset]

/-! ### Helper bounds on `cauchyValue` for bounded functions -/

private lemma exists_abs_bound_of_periodic {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |v y| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hv_cont hv_per
  exact ⟨max M 0, le_max_right M 0, fun y =>
    (show |v y| ≤ M by simpa [Real.norm_eq_abs] using hM y).trans (le_max_left M 0)⟩

private lemma cauchyValue_mono_of_bddBelow {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} {cL mv : ℝ}
    (hL_lb : ∀ z u, cL ≤ L z u) (hv_lb : ∀ z, mv ≤ v z)
    (hvw : ∀ z, v z ≤ w z) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyValue L v x t ≤ cauchyValue L w x t := by
  have hne : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x t ω ∧ r = cauchyAction L w x t ω}.Nonempty :=
    ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨ω, hω, rfl⟩
  refine (cauchyValue_le_action hL_lb hv_lb ht hω).trans ?_
  unfold cauchyAction
  linarith [hvw (path x t ω 0)]

private lemma cauchyValue_add_const_of_bddBelow {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {cL mv : ℝ}
    (hL_lb : ∀ z u, cL ≤ L z u) (hv_lb : ∀ z, mv ≤ v z)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyValue L (fun y => v y + c) x t = cauchyValue L v x t + c := by
  have hvc_lb : ∀ z, mv + c ≤ v z + c := fun z => by linarith [hv_lb z]
  have hne_v : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x t ω ∧ r = cauchyAction L v x t ω}.Nonempty :=
    ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
  have hne_vc : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x t ω ∧ r = cauchyAction L (fun y => v y + c) x t ω}.Nonempty :=
    ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
  apply le_antisymm
  · suffices cauchyValue L (fun y => v y + c) x t - c ≤ cauchyValue L v x t by linarith
    refine le_csInf hne_v ?_
    rintro _ ⟨ω, hω, rfl⟩
    have hle := cauchyValue_le_action hL_lb hvc_lb ht hω
    unfold cauchyAction at hle ⊢
    linarith
  · refine le_csInf hne_vc ?_
    rintro _ ⟨ω, hω, rfl⟩
    have hle := cauchyValue_le_action hL_lb hv_lb ht hω
    unfold cauchyAction at hle ⊢
    linarith

private lemma cauchyValue_abs_sub_le_of_bdd {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} {cL mv mw M : ℝ}
    (hL_lb : ∀ z u, cL ≤ L z u) (hv_lb : ∀ z, mv ≤ v z) (hw_lb : ∀ z, mw ≤ w z)
    (hdiff : ∀ z, |v z - w z| ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    |cauchyValue L v x t - cauchyValue L w x t| ≤ M := by
  have h1 : cauchyValue L v x t ≤ cauchyValue L w x t + M := by
    rw [← cauchyValue_add_const_of_bddBelow hL_lb hw_lb M ht x]
    exact cauchyValue_mono_of_bddBelow hL_lb hv_lb
      (fun z => by linarith [(abs_le.mp (hdiff z)).2]) ht x
  have h2 : cauchyValue L w x t ≤ cauchyValue L v x t + M := by
    rw [← cauchyValue_add_const_of_bddBelow hL_lb hv_lb M ht x]
    exact cauchyValue_mono_of_bddBelow hL_lb hw_lb
      (fun z => by linarith [(abs_le.mp (hdiff z)).1]) ht x
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma cauchyValue_bdd_of_bdd {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hv_bdd : ∀ z, |v z| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ B : ℝ, ∀ x, |cauchyValue L v x t| ≤ B := by
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  have hL_lb : ∀ z u, -K ≤ L z u := fun z u => by
    have hnn : 0 ≤ θ / 4 * ‖u‖ ^ 2 := by have := hL.theta_pos; positivity
    linarith [(hK z u).1]
  have hv_lb : ∀ z, -M ≤ v z := fun z => (abs_le.mp (hv_bdd z)).1
  refine ⟨K * t + M, fun x => ?_⟩
  have hlow : -K * t + (-M) ≤ cauchyValue L v x t := by
    have hne : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L x t ω ∧ r = cauchyAction L v x t ω}.Nonempty :=
      ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨ω, hω, rfl⟩
    unfold cauchyAction
    have hint := intervalIntegral.integral_mono_on ht intervalIntegrable_const hω.2
      fun τ _ => hL_lb (path x t ω τ) (ω τ)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    linarith [hv_lb (path x t ω 0)]
  have hup : cauchyValue L v x t ≤ K * t + M := by
    have hle := cauchyValue_le_action hL_lb hv_lb ht (cauchyAdmissible_zero L x t)
    unfold cauchyAction at hle
    have hpath0 : ∀ r, path x t (0 : ℝ → EuclideanSpace ℝ (Fin n)) r = x := fun r => by
      simp [path]
    simp only [hpath0, Pi.zero_apply] at hle
    have hL0 : L x 0 ≤ K := by simpa using (hK x 0).2
    have hint : (∫ _ in (0 : ℝ)..t, L x 0) ≤ K * t := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      nlinarith
    have hvx : v x ≤ M := (abs_le.mp (hv_bdd x)).2
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Lemma 7.4 (1): Semigroup property -/

private lemma cauchyValue_add_of_bddBelow {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {cL mv : ℝ}
    (hL_lb : ∀ z u, cL ≤ L z u) (hv_lb : ∀ z, mv ≤ v z)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyValue L v x (t + s) = cauchyValue L (fun z => cauchyValue L v z s) x t := by
  have hst : s ≤ t + s := by linarith
  rw [cauchyValue_dpp hL_lb hv_lb x hs hst]
  unfold cauchyValue
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · -- Direction 1: shift ω on [s, t+s] to ω1(τ) = ω(τ + s) on [0, t]
    rintro ⟨ω, hω, rfl⟩
    let ω1 : ℝ → EuclideanSpace ℝ (Fin n) := fun τ => ω (τ + s)
    have hpath_eq : ∀ τ, path x t ω1 τ = path x (t + s) ω (τ + s) := fun τ => by
      unfold path ω1
      rw [intervalIntegral.integral_comp_add_right]
    have hω_st : IntervalIntegrable ω volume s (t + s) :=
      hω.1.mono_set (by rw [uIcc_of_le hst, uIcc_of_le (by linarith : 0 ≤ t + s)]
                        exact Icc_subset_Icc hs le_rfl)
    have hω1_int : IntervalIntegrable ω1 volume 0 t := by
      simpa only [ω1, sub_self, add_sub_cancel_right] using hω_st.comp_add_right s
    have hL_st : IntervalIntegrable (fun τ => L (path x (t + s) ω τ) (ω τ)) volume s (t + s) :=
      hω.2.mono_set (by rw [uIcc_of_le hst, uIcc_of_le (by linarith : 0 ≤ t + s)]
                        exact Icc_subset_Icc hs le_rfl)
    have hL1_int : IntervalIntegrable (fun τ => L (path x t ω1 τ) (ω1 τ)) volume 0 t := by
      have h1 := hL_st.comp_add_right s
      simpa only [sub_self, add_sub_cancel_right, hpath_eq, ω1] using h1
    refine ⟨ω1, ⟨hω1_int, hL1_int⟩, ?_⟩
    unfold cauchyAction
    have hint_eq : (∫ τ in (0 : ℝ)..t, L (path x t ω1 τ) (ω1 τ)) =
        ∫ τ in s..(t + s), L (path x (t + s) ω τ) (ω τ) := by
      have h1 := intervalIntegral.integral_comp_add_right
        (fun τ => L (path x (t + s) ω τ) (ω τ)) (a := (0 : ℝ)) (b := t) s
      simpa only [zero_add, hpath_eq, ω1] using h1
    rw [hint_eq, hpath_eq 0, zero_add]
  · -- Direction 2: extend ω1 on [0, t] to ω on [0, t+s] by 0 on [0, s] and ω1(· - s) on (s, t+s]
    rintro ⟨ω1, hω1, rfl⟩
    let ω : ℝ → EuclideanSpace ℝ (Fin n) := fun τ => if τ ≤ s then 0 else ω1 (τ - s)
    have hω_0s : IntervalIntegrable ω volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
      refine (integrableOn_const (C := (0 : EuclideanSpace ℝ (Fin n))) (by simp)).congr_fun
        (fun τ hτ => ?_) measurableSet_Ioc
      simp only [ω, hτ.2, ↓reduceIte]
    have hω_st : IntervalIntegrable ω volume s (t + s) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      have hcomp : IntervalIntegrable (fun τ => ω1 (τ - s)) volume s (t + s) := by
        simpa only [zero_add] using hω1.1.comp_sub_right s
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hcomp
      refine hcomp.congr_fun (fun τ hτ => ?_) measurableSet_Ioc
      simp only [ω, not_le.mpr hτ.1, ↓reduceIte]
    have hω_int : IntervalIntegrable ω volume 0 (t + s) := hω_0s.trans hω_st
    have hpath_st : ∀ τ ∈ Set.Icc s (t + s), path x (t + s) ω τ = path x t ω1 (τ - s) := by
      intro τ hτ
      unfold path
      congr 1
      rw [intervalIntegral.integral_symm τ (t + s), intervalIntegral.integral_symm (τ - s) t]
      congr 1
      have heq_Ioc : Set.EqOn ω (fun σ => ω1 (σ - s)) (Set.uIoc τ (t + s)) := by
        intro σ hσ
        rw [Set.uIoc_of_le hτ.2] at hσ
        simp only [ω, not_le.mpr (lt_of_le_of_lt hτ.1 hσ.1), ↓reduceIte]
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ => heq_Ioc hσ)]
      have hsub := intervalIntegral.integral_comp_sub_right ω1 (a := τ) (b := t + s) s
      simpa only [add_sub_cancel_right] using hsub
    have hpath_0s : ∀ τ ∈ Set.Icc 0 s, path x (t + s) ω τ = path x t ω1 0 := by
      intro τ hτ
      have hsplit : path x (t + s) ω τ = path x (t + s) ω s + ∫ σ in s..τ, ω σ := by
        unfold path
        rw [add_assoc]
        congr 1
        have h1 : IntervalIntegrable ω volume (t + s) s := hω_st.symm
        have h2 : IntervalIntegrable ω volume s τ :=
          (hω_0s.mono_set (by
            rw [uIcc_of_le hτ.2, uIcc_of_le hs]
            exact Icc_subset_Icc hτ.1 le_rfl)).symm
        exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      rw [hsplit, hpath_st s ⟨le_rfl, hst⟩, sub_self]
      have hzero : ∫ σ in s..τ, ω σ = 0 := by
        rw [intervalIntegral.integral_symm τ s]
        have h0 : ∫ σ in τ..s, ω σ = 0 := by
          have heq0 : Set.EqOn ω 0 (Set.uIoc τ s) := by
            intro σ hσ
            rw [Set.uIoc_of_le hτ.2] at hσ
            simp only [ω, hσ.2, ↓reduceIte, Pi.zero_apply]
          rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ => heq0 hσ)]
          simp
        rw [h0, neg_zero]
      rw [hzero, add_zero]
    have hL_0s : IntervalIntegrable (fun τ => L (path x (t + s) ω τ) (ω τ)) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
      refine (integrableOn_const (C := L (path x t ω1 0) 0) (by simp)).congr_fun
        (fun τ hτ => ?_) measurableSet_Ioc
      have hτ_Icc : τ ∈ Set.Icc 0 s := ⟨hτ.1.le, hτ.2⟩
      simp only [hpath_0s τ hτ_Icc, ω, hτ.2, ↓reduceIte]
    have hL_st : IntervalIntegrable (fun τ => L (path x (t + s) ω τ) (ω τ)) volume s (t + s) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      have hcomp : IntervalIntegrable (fun τ => L (path x t ω1 (τ - s)) (ω1 (τ - s)))
          volume s (t + s) := by
        simpa only [zero_add] using hω1.2.comp_sub_right s
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hcomp
      refine hcomp.congr_fun (fun τ hτ => ?_) measurableSet_Ioc
      have hτ_Icc : τ ∈ Set.Icc s (t + s) := ⟨hτ.1.le, hτ.2⟩
      simp only [hpath_st τ hτ_Icc, ω, not_le.mpr hτ.1, ↓reduceIte]
    refine ⟨ω, ⟨hω_int, hL_0s.trans hL_st⟩, ?_⟩
    unfold cauchyAction
    have hint_eq : (∫ τ in s..(t + s), L (path x (t + s) ω τ) (ω τ)) =
        ∫ τ in (0 : ℝ)..t, L (path x t ω1 τ) (ω1 τ) := by
      have heq : Set.EqOn (fun τ => L (path x (t + s) ω τ) (ω τ))
          (fun τ => L (path x t ω1 (τ - s)) (ω1 (τ - s))) (Set.uIoc s (t + s)) := by
        intro τ hτ
        rw [Set.uIoc_of_le hst] at hτ
        simp only [hpath_st τ ⟨hτ.1.le, hτ.2⟩, ω, not_le.mpr hτ.1, ↓reduceIte]
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => heq hτ)]
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun τ => L (path x t ω1 τ) (ω1 τ)) (a := s) (b := t + s) s
      simpa only [sub_self, add_sub_cancel_right] using hsub
    rw [hint_eq, hpath_st s ⟨le_rfl, hst⟩, sub_self]

/-- **Lemma 7.4 (semigroup property)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 178–182): for `t, s ≥ 0`, `T_{t+s}⁻ v = T_t⁻ (T_s⁻ v)`. -/
theorem laxOleinikSemigroup_add {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L (t + s) v x =
      laxOleinikSemigroup L t (laxOleinikSemigroup L s v) x := by
  obtain ⟨K, _, hL_lb⟩ := hL.lower_bound
  obtain ⟨M, _, hv_bdd⟩ := exists_abs_bound_of_periodic hv_cont hv_per
  exact cauchyValue_add_of_bddBelow hL_lb (fun z => (abs_le.mp (hv_bdd z)).1) ht hs x

/-! ### Lemma 7.4 (2)–(3) and Item 3: Monotonicity, constants, and sup-norm contraction -/

/-- **Lemma 7.4 (monotonicity)** (Tran, `chapter-weakkam.tex`, lines 178–184):
if `v ≤ w`, then `T_t⁻ v ≤ T_t⁻ w` for all `t ≥ 0`. -/
theorem laxOleinikSemigroup_mono {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (_hw_cont : Continuous w) (_hw_per : AnalysisBase.Domains.IsPeriodic w)
    (hvw : ∀ y, v y ≤ w y) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L t v x ≤ laxOleinikSemigroup L t w x := by
  obtain ⟨K, _, hL_lb⟩ := hL.lower_bound
  obtain ⟨M, _, hv_bdd⟩ := exists_abs_bound_of_periodic hv_cont hv_per
  exact cauchyValue_mono_of_bddBelow hL_lb (fun z => (abs_le.mp (hv_bdd z)).1) hvw ht x

/-- **Lemma 7.4 (commutation with constants)** (Tran, `chapter-weakkam.tex`, lines 178–186):
`T_t⁻ (v + c) = T_t⁻ v + c` for all `t ≥ 0` and `c ∈ ℝ`. -/
theorem laxOleinikSemigroup_add_const {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L t (fun y => v y + c) x = laxOleinikSemigroup L t v x + c := by
  obtain ⟨K, _, hL_lb⟩ := hL.lower_bound
  obtain ⟨M, _, hv_bdd⟩ := exists_abs_bound_of_periodic hv_cont hv_per
  exact cauchyValue_add_const_of_bddBelow hL_lb (fun z => (abs_le.mp (hv_bdd z)).1) c ht x

/-- **Sup-norm contraction** (consequence of monotonicity and commutation with constants in
Lemma 7.4, `chapter-weakkam.tex`, lines 184–186):
`sup_x |T_t⁻ v x - T_t⁻ w x| ≤ sup_y |v y - w y|` for all `t ≥ 0`. -/
theorem laxOleinikSemigroup_iSup_abs_sub_le {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hw_cont : Continuous w) (hw_per : AnalysisBase.Domains.IsPeriodic w)
    {t : ℝ} (ht : 0 ≤ t) :
    (⨆ x : EuclideanSpace ℝ (Fin n),
        |laxOleinikSemigroup L t v x - laxOleinikSemigroup L t w x|) ≤
      ⨆ y : EuclideanSpace ℝ (Fin n), |v y - w y| := by
  obtain ⟨K, _, hL_lb⟩ := hL.lower_bound
  obtain ⟨Mv, _, hv_bdd⟩ := exists_abs_bound_of_periodic hv_cont hv_per
  obtain ⟨Mw, _, hw_bdd⟩ := exists_abs_bound_of_periodic hw_cont hw_per
  have hbdd_vw : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) => |v y - w y|) := by
    refine ⟨Mv + Mw, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (abs_sub _ _).trans (by linarith [hv_bdd y, hw_bdd y])
  refine ciSup_le fun x => ?_
  exact cauchyValue_abs_sub_le_of_bdd hL_lb
    (fun z => (abs_le.mp (hv_bdd z)).1)
    (fun z => (abs_le.mp (hw_bdd z)).1)
    (fun z => le_ciSup hbdd_vw z) ht x

/-! ### Lemma 7.4 (4): Uniform convergence `T_t⁻ v → v` as `t → 0⁺` -/

private lemma uniformContinuous_of_periodic {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v) :
    UniformContinuous v := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let R : ℝ := Real.sqrt n + 2
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  have huc := hcomp.uniformContinuousOn_of_continuous hv_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun x y hxy => ?_⟩
  let k : Fin n → ℤ := fun i => -⌊x i⌋
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (k i : ℝ))
  have hx_eq : x + z = WithLp.toLp 2 (fun i => Int.fract (x i)) := by
    ext i
    simp only [PiLp.add_apply, z, k, Int.cast_neg]
    have := Int.fract_add_floor (x i)
    linarith
  have hnorm_xz : ‖x + z‖ ≤ Real.sqrt n := by
    have hsq : ‖x + z‖ ^ 2 ≤ (n : ℝ) := by
      rw [hx_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖Int.fract (x i)‖ ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
            have h1 := (Int.fract_lt_one (x i)).le
            nlinarith [Int.fract_nonneg (x i)]
        _ = (n : ℝ) := by simp
    exact Real.le_sqrt_of_sq_le hsq
  have hmem_x : x + z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  have hdist_xy : ‖(y + z) - (x + z)‖ < min δ 1 := by
    have hsub : (y + z) - (x + z) = y - x := by abel
    rw [hsub, ← dist_eq_norm, dist_comm]
    exact hxy
  have hmem_y : y + z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y + z‖ ≤ ‖x + z‖ + ‖(y + z) - (x + z)‖ := by
      simpa only [add_sub_cancel] using norm_add_le (x + z) ((y + z) - (x + z))
    have hlt1 : ‖(y + z) - (x + z)‖ < 1 := lt_of_lt_of_le hdist_xy (min_le_right _ _)
    dsimp [R]
    linarith
  have hdist_lt : dist (x + z) (y + z) < δ := by
    rw [dist_comm, dist_eq_norm]
    exact lt_of_lt_of_le hdist_xy (min_le_left _ _)
  have hper_x : v (x + z) = v x := hv_per k x
  have hper_y : v (y + z) = v y := hv_per k y
  rw [← hper_x, ← hper_y]
  exact hδ (x + z) hmem_x (y + z) hmem_y hdist_lt

private lemma exists_lipschitz_approx_of_periodic {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Kv : NNReal) (w : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith Kv w ∧ (∃ Mw, ∀ y, |w y| ≤ Mw) ∧ ∀ x, |v x - w x| ≤ ε := by
  obtain ⟨M, hM_nn, hv_bdd⟩ := exists_abs_bound_of_periodic hv_cont hv_per
  have hv_uc : UniformContinuous v := uniformContinuous_of_periodic hv_cont hv_per
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hv_uc ε hε
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := bumpKernel volume r hr_pos
  let w : EuclideanSpace ℝ (Fin n) → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := bumpKernel_contDiff volume r hr_pos
  have hρ_nn : ∀ y, 0 ≤ ρ y := bumpKernel_nonneg volume r hr_pos
  have hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r :=
    tsupport_bumpKernel volume r hr_pos
  have hρ_int : ∫ y, ρ y = 1 := integral_bumpKernel volume r hr_pos
  have hρ_comp : HasCompactSupport ρ := hasCompactSupport_bumpKernel volume r hr_pos
  -- Uniform approximation |v x - w x| ≤ ε
  have happrox : ∀ x, |v x - w x| ≤ ε := by
    intro x
    have hint1 : Integrable (fun y => ρ y * v (x - y)) volume :=
      (hρ_cd.continuous.mul (hv_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hρ_comp.mul_right
    have hint2 : Integrable (fun y => ρ y * v x) volume :=
      (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const (v x)
    have hdiff_eq : w x - v x = ∫ y, ρ y * (v (x - y) - v x) := by
      have hw_eq : w x = ∫ y, ρ y * v (x - y) := by simp [w, convolution_def]
      have hvx_eq : v x = ∫ y, ρ y * v x := by
        rw [MeasureTheory.integral_mul_const, hρ_int, one_mul]
      have hsub_eq : w x - v x = (∫ y, ρ y * v (x - y)) - (∫ y, ρ y * v x) :=
        congrArg₂ (· - ·) hw_eq hvx_eq
      rw [hsub_eq, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [abs_sub_comm, hdiff_eq]
    have hdom : Integrable (fun y => ρ y * ε) volume :=
      (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const ε
    have hnorm := norm_integral_le_integral_norm (μ := volume) (fun y => ρ y * (v (x - y) - v x))
    rw [Real.norm_eq_abs] at hnorm
    have hle : (∫ y, ‖ρ y * (v (x - y) - v x)‖) ≤ ∫ y, ρ y * ε := by
      refine integral_mono ((hint1.sub hint2).congr (Eventually.of_forall fun y => by
        dsimp only [Pi.sub_apply]; ring)).norm hdom fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
      by_cases hy : y ∈ tsupport ρ
      · have hy_ball : ‖y‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hρ_supp hy
        have hdist : dist (x - y) x < δ := by
          rw [dist_eq_norm, show x - y - x = -y by abel, norm_neg]
          exact lt_of_le_of_lt hy_ball (half_lt_self hδ_pos)
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hδ hdist).le) (hρ_nn y)
      · have h0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [h0]
    calc |∫ y, ρ y * (v (x - y) - v x)|
        ≤ ∫ y, ‖ρ y * (v (x - y) - v x)‖ := hnorm
      _ ≤ ∫ y, ρ y * ε := hle
      _ = ε := by rw [MeasureTheory.integral_mul_const, hρ_int, one_mul]
  -- Boundedness |w x| ≤ M
  have hw_bdd : ∀ x, |w x| ≤ M := by
    intro x
    have hw_eq : w x = ∫ y, ρ y * v (x - y) := by simp [w, convolution_def]
    rw [hw_eq]
    have hint1 : Integrable (fun y => ρ y * v (x - y)) volume :=
      (hρ_cd.continuous.mul (hv_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hρ_comp.mul_right
    have hdom : Integrable (fun y => ρ y * M) volume :=
      (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const M
    calc |∫ y, ρ y * v (x - y)|
        ≤ ∫ y, ‖ρ y * v (x - y)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => ρ y * v (x - y))
      _ ≤ ∫ y, ρ y * M := by
          refine integral_mono hint1.norm hdom fun y => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
          exact mul_le_mul_of_nonneg_left (hv_bdd (x - y)) (hρ_nn y)
      _ = M := by rw [MeasureTheory.integral_mul_const, hρ_int, one_mul]
  -- Global Lipschitz bound on w via Lipschitz bound on ρ
  obtain ⟨Lρ, hLρ_nn, hLρ⟩ : ∃ Lρ : ℝ, 0 ≤ Lρ ∧ ∀ z, ‖fderiv ℝ ρ z‖ ≤ Lρ := by
    have hfd_cont : Continuous (fderiv ℝ ρ) := hρ_cd.continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).exists_bound_of_continuousOn
      hfd_cont.continuousOn
    refine ⟨max C 0, le_max_right C 0, fun z => ?_⟩
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
    · exact (hC z hz).trans (le_max_left C 0)
    · have hnot : z ∉ tsupport ρ := fun hmem => hz (hρ_supp hmem)
      have hev : ρ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right C 0
  have hρ_lip : LipschitzWith ⟨Lρ, hLρ_nn⟩ ρ :=
    lipschitzWith_of_nnnorm_fderiv_le (hρ_cd.differentiable (by simp))
      (fun z => by exact_mod_cast hLρ z)
  let V : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + 1))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let Kv : ℝ := max (Lρ * M * V) (2 * M)
  have hKv_nn : 0 ≤ Kv := le_trans (by positivity) (le_max_right _ _)
  have hw_lip : LipschitzWith ⟨Kv, hKv_nn⟩ w := by
    refine LipschitzWith.of_dist_le_mul fun x z => ?_
    rw [Real.dist_eq, dist_eq_norm]
    by_cases hxz : ‖x - z‖ ≤ 1
    · have hw_eq' : ∀ a : EuclideanSpace ℝ (Fin n), w a = ∫ y, ρ (a - y) * v y := fun a => by
        have h1 : w a = ∫ y, ρ y * v (a - y) := by simp [w, convolution_def]
        rw [h1]
        simpa only [sub_sub_cancel] using
          (MeasureTheory.integral_sub_left_eq_self (fun y => ρ y * v (a - y)) volume a).symm
      have hint_a : ∀ a : EuclideanSpace ℝ (Fin n), Integrable (fun y => ρ (a - y) * v y) volume := by
        intro a
        have hcomp_a : HasCompactSupport (fun y => ρ (a - y)) := by
          have : (fun y => ρ (a - y)) = ρ ∘ (fun y => a - y) := rfl
          rw [this]
          exact hρ_comp.comp_homeomorph (Homeomorph.subLeft a)
        exact ((hρ_cd.continuous.comp (continuous_const.sub continuous_id)).mul hv_cont).integrable_of_hasCompactSupport
          hcomp_a.mul_right
      rw [hw_eq' x, hw_eq' z, ← integral_sub (hint_a x) (hint_a z)]
      have hrew : (fun y => ρ (x - y) * v y - ρ (z - y) * v y) =
          fun y => (ρ (x - y) - ρ (z - y)) * v y := by ext y; ring
      rw [hrew]
      let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x (r + 1)
      have hsupp_B : ∀ y ∉ B, (ρ (x - y) - ρ (z - y)) * v y = 0 := by
        intro y hy
        have hgt : r + 1 < ‖y - x‖ := by
          simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
        have hx0 : ρ (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
          have h1 : ‖x - y‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hρ_supp hmem
          rw [norm_sub_rev] at h1
          linarith
        have hz0 : ρ (z - y) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
          have h1 : ‖z - y‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hρ_supp hmem
          have htri : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (y - z) (z - x)
          rw [norm_sub_rev] at h1
          rw [norm_sub_rev z x] at htri
          linarith
        simp [hx0, hz0]
      have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
      have hint_eq_B : (∫ y, (ρ (x - y) - ρ (z - y)) * v y) =
          ∫ y in B, (ρ (x - y) - ρ (z - y)) * v y := by
        rw [← MeasureTheory.integral_indicator hB_meas]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ B
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, hsupp_B y hy]
      rw [hint_eq_B]
      have hvol_B : (volume B).toReal = V := by
        dsimp [B, V]
        have hpre : (fun y => x + y) ⁻¹' Metric.closedBall x (r + 1) =
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + 1) := by
          ext y
          simp [Metric.mem_closedBall, dist_eq_norm]
        have hmeas : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + 1)) =
            volume (Metric.closedBall x (r + 1)) := by
          rw [← hpre]
          exact (measurePreserving_add_left volume x).measure_preimage
            isClosed_closedBall.measurableSet.nullMeasurableSet
        rw [hmeas]
      have hdom_B : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => Lρ * ‖x - z‖ * M) B volume :=
        integrableOn_const (by
          rw [← lt_top_iff_ne_top]
          exact measure_closedBall_lt_top)
      have hint_B : IntegrableOn (fun y => (ρ (x - y) - ρ (z - y)) * v y) B volume :=
        ((hint_a x).sub (hint_a z)).congr (Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; ring) |>.integrableOn
      calc |∫ y in B, (ρ (x - y) - ρ (z - y)) * v y|
          ≤ ∫ y in B, ‖(ρ (x - y) - ρ (z - y)) * v y‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict B) (fun y => (ρ (x - y) - ρ (z - y)) * v y)
        _ ≤ ∫ _ in B, Lρ * ‖x - z‖ * M := by
            refine integral_mono hint_B.norm hdom_B fun y => ?_
            rw [Real.norm_eq_abs, abs_mul]
            have hlip_y : |ρ (x - y) - ρ (z - y)| ≤ Lρ * ‖x - z‖ := by
              have h1 := hρ_lip.dist_le_mul (x - y) (z - y)
              rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at h1
              exact h1
            exact mul_le_mul hlip_y (hv_bdd y) (abs_nonneg _) (by positivity)
        _ = (volume B).toReal * (Lρ * ‖x - z‖ * M) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ = (Lρ * M * V) * ‖x - z‖ := by rw [hvol_B]; ring
        _ ≤ Kv * ‖x - z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · have hgt : 1 ≤ ‖x - z‖ := le_of_not_ge hxz
      calc |w x - w z| ≤ |w x| + |w z| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hw_bdd x, hw_bdd z]
        _ ≤ (2 * M) * ‖x - z‖ := by nlinarith
        _ ≤ Kv * ‖x - z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact ⟨⟨Kv, hKv_nn⟩, w, hw_lip, ⟨M, hw_bdd⟩, happrox⟩

/-- For bounded Lipschitz initial data `w`, the value function satisfies
`|u(x, t) - w(x)| ≤ C t`. -/
lemma cauchyValue_lipschitz_close_to_init {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {Kv : NNReal} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzWith Kv w) {Mw : ℝ} (hw_bdd : ∀ y, |w y| ≤ Mw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n),
      |cauchyValue L w x t - w x| ≤ C * t := by
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  have hL_lb : ∀ z u, -K ≤ L z u := fun z u => by
    have hnn : 0 ≤ θ / 4 * ‖u‖ ^ 2 := by positivity
    linarith [(hK z u).1]
  have hw_lb : ∀ z, -Mw ≤ w z := fun z => (abs_le.mp (hw_bdd z)).1
  refine ⟨K + (Kv : ℝ) ^ 2 / θ, by positivity, fun t ht x => ?_⟩
  -- Upper bound via zero velocity
  have hup : cauchyValue L w x t - w x ≤ (K + (Kv : ℝ) ^ 2 / θ) * t := by
    have hle := cauchyValue_le_action hL_lb hw_lb ht (cauchyAdmissible_zero L x t)
    unfold cauchyAction at hle
    have hpath0 : ∀ r, path x t (0 : ℝ → EuclideanSpace ℝ (Fin n)) r = x := fun r => by
      simp [path]
    simp only [hpath0, Pi.zero_apply] at hle
    have hL0 : L x 0 ≤ K := by simpa using (hK x 0).2
    have hint : (∫ _ in (0 : ℝ)..t, L x 0) ≤ K * t := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      nlinarith
    have hnn : 0 ≤ (Kv : ℝ) ^ 2 / θ * t := by positivity
    linarith
  -- Lower bound via completing the square pointwise in r
  have hlow : -((K + (Kv : ℝ) ^ 2 / θ) * t) ≤ cauchyValue L w x t - w x := by
    suffices w x - (K + (Kv : ℝ) ^ 2 / θ) * t ≤ cauchyValue L w x t by linarith
    have hne : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L x t ω ∧ r = cauchyAction L w x t ω}.Nonempty :=
      ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨ω, hω, rfl⟩
    unfold cauchyAction
    have hpw : ∀ r ∈ Set.Icc (0 : ℝ) t,
        (Kv : ℝ) * ‖ω r‖ - (K + (Kv : ℝ) ^ 2 / θ) ≤ L (path x t ω r) (ω r) := by
      intro r _
      have hsq_nn : 0 ≤ (θ / 4) * (‖ω r‖ - 2 * (Kv : ℝ) / θ) ^ 2 := by positivity
      have hid : (θ / 4) * ‖ω r‖ ^ 2 - (Kv : ℝ) * ‖ω r‖ + (Kv : ℝ) ^ 2 / θ =
          (θ / 4) * (‖ω r‖ - 2 * (Kv : ℝ) / θ) ^ 2 := by
        field_simp [ne_of_gt hθ]
        ring
      have hquad := (hK (path x t ω r) (ω r)).1
      linarith
    have hint_lhs : IntervalIntegrable (fun r => (Kv : ℝ) * ‖ω r‖ - (K + (Kv : ℝ) ^ 2 / θ))
        volume 0 t :=
      (hω.1.norm.const_mul (Kv : ℝ)).sub intervalIntegrable_const
    have hint_le := intervalIntegral.integral_mono_on ht hint_lhs hω.2 hpw
    rw [intervalIntegral.integral_sub (hω.1.norm.const_mul (Kv : ℝ)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hint_le
    have hdisp : ‖path x t ω 0 - x‖ ≤ ∫ r in (0 : ℝ)..t, ‖ω r‖ := by
      have hpath0 : path x t ω 0 - x = -(∫ r in (0 : ℝ)..t, ω r) := by
        unfold path
        rw [add_sub_cancel_left, intervalIntegral.integral_symm 0 t]
      rw [hpath0, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm ht
    have hwlip : w x - w (path x t ω 0) ≤ (Kv : ℝ) * ‖path x t ω 0 - x‖ := by
      have h1 := hw_lip.dist_le_mul x (path x t ω 0)
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h1
      exact (le_abs_self _).trans h1
    have hmul := mul_le_mul_of_nonneg_left hdisp Kv.coe_nonneg
    linarith
  rw [abs_le]
  exact ⟨hlow, hup⟩

/-- **Lemma 7.4 (uniform convergence as `t → 0⁺`)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 178–188):
for continuous `ℤⁿ`-periodic `v`, `T_t⁻ v → v` uniformly on `ℝⁿ` as `t → 0⁺`. -/
theorem laxOleinikSemigroup_tendstoUniformly_zero {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v) :
    TendstoUniformly (fun t => laxOleinikSemigroup L t v) v (𝓝[≥] (0 : ℝ)) := by
  obtain ⟨K, _, hL_lb⟩ := hL.lower_bound
  obtain ⟨Mv, _, hv_bdd⟩ := exists_abs_bound_of_periodic hv_cont hv_per
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨Kv, w, hw_lip, ⟨Mw, hw_bdd⟩, happrox⟩ :=
    exists_lipschitz_approx_of_periodic hv_cont hv_per (ε := ε / 3) (by positivity)
  obtain ⟨C, hC_nn, hC⟩ := cauchyValue_lipschitz_close_to_init hL hw_lip hw_bdd
  let δ : ℝ := ε / (3 * (C + 1))
  have hδ_pos : 0 < δ := by positivity
  have hmem : Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := Ico_mem_nhdsGE hδ_pos
  filter_upwards [hmem] with t ⟨ht_nn, ht_lt⟩ x
  rw [Real.dist_eq, abs_sub_comm]
  change |cauchyValue L v x t - v x| < ε
  have h1 : |cauchyValue L v x t - cauchyValue L w x t| ≤ ε / 3 :=
    cauchyValue_abs_sub_le_of_bdd hL_lb (fun z => (abs_le.mp (hv_bdd z)).1)
      (fun z => (abs_le.mp (hw_bdd z)).1) happrox ht_nn x
  have h2 : |cauchyValue L w x t - w x| ≤ C * t := hC t ht_nn x
  have h3 : |w x - v x| ≤ ε / 3 := by rw [abs_sub_comm]; exact happrox x
  have hCt : C * t < ε / 3 := by
    have hlt1 : C * t ≤ (C + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_nn
    have hlt2 : (C + 1) * t < (C + 1) * δ := mul_lt_mul_of_pos_left ht_lt (by positivity)
    have hδ_eq : (C + 1) * δ = ε / 3 := by
      dsimp [δ]
      field_simp [show C + 1 ≠ 0 by positivity]
    linarith
  have htri : |cauchyValue L v x t - v x| ≤
      |cauchyValue L v x t - cauchyValue L w x t| +
      |cauchyValue L w x t - w x| + |w x - v x| := by
    have heq : cauchyValue L v x t - v x =
        ((cauchyValue L v x t - cauchyValue L w x t) + (cauchyValue L w x t - w x)) +
          (w x - v x) := by ring
    have h12 := abs_add_le (cauchyValue L v x t - cauchyValue L w x t) (cauchyValue L w x t - w x)
    have h123 := abs_add_le
      ((cauchyValue L v x t - cauchyValue L w x t) + (cauchyValue L w x t - w x)) (w x - v x)
    rw [heq]
    linarith
  linarith

/-! ### Lemma 7.4 (5): Uniform continuity of `t ↦ T_t⁻ v` -/

/-- **Lemma 7.4 (uniform continuity in time)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 178–190):
for continuous `ℤⁿ`-periodic `v`, `t ↦ T_t⁻ v` is uniformly continuous on `[0, ∞)` in the
uniform norm. -/
theorem laxOleinikSemigroup_uniformContinuous_time {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v) :
    ∀ ε > 0, ∃ δ > 0, ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ),
      |t₁ - t₂| < δ →
        (⨆ x : EuclideanSpace ℝ (Fin n),
          |laxOleinikSemigroup L t₁ v x - laxOleinikSemigroup L t₂ v x|) ≤ ε := by
  obtain ⟨K, _, hL_lb⟩ := hL.lower_bound
  obtain ⟨Mv, _, hv_bdd⟩ := exists_abs_bound_of_periodic hv_cont hv_per
  have htend := laxOleinikSemigroup_tendstoUniformly_zero hL hv_cont hv_per
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at htend
  have hev := htend ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hdist => ?_⟩
  have hstep : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ - s₁ < δ →
      ∀ x : EuclideanSpace ℝ (Fin n),
        |laxOleinikSemigroup L s₂ v x - laxOleinikSemigroup L s₁ v x| ≤ ε := by
    intro s₁ s₂ hs₁ hs₁₂ hdiff x
    let h : ℝ := s₂ - s₁
    have hh_nn : 0 ≤ h := sub_nonneg.mpr hs₁₂
    have hs₂_eq : s₂ = s₁ + h := by dsimp [h]; ring
    rw [hs₂_eq, laxOleinikSemigroup_add hL hv_cont hv_per hs₁ hh_nn x]
    obtain ⟨Bh, hBh⟩ := cauchyValue_bdd_of_bdd hL hv_bdd hh_nn
    have hdiff_h : ∀ z, |laxOleinikSemigroup L h v z - v z| ≤ ε := fun z => by
      have hh_mem : h ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici (0 : ℝ) := by
        refine ⟨?_, hh_nn⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hh_nn]
        exact hdiff
      have h1 := hδ hh_mem z
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact h1.le
    exact cauchyValue_abs_sub_le_of_bdd hL_lb
      (fun z => (abs_le.mp (hBh z)).1)
      (fun z => (abs_le.mp (hv_bdd z)).1)
      hdiff_h hs₁ x
  refine ciSup_le fun x => ?_
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_sub_comm]
    have hdiff : t₂ - t₁ < δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      exact hdist
    exact hstep t₁ t₂ ht₁ hle hdiff x
  · exact hstep t₂ t₁ ht₂ hle (by rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; exact hdist) x

/-! ### Continuity in `x` (Definition 7.3) -/

/-- **Continuity of `x ↦ T_t⁻ u₀ x`** (Tran, `chapter-weakkam.tex`, Definition 7.3, lines 161–168):
for `t ≥ 0` and continuous `ℤⁿ`-periodic `u₀`, `laxOleinikSemigroup L t u₀` is continuous on
`ℝⁿ`. -/
theorem laxOleinikSemigroup_continuous {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (laxOleinikSemigroup L t u₀) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have heq : laxOleinikSemigroup L 0 u₀ = u₀ := funext (laxOleinikSemigroup_zero L u₀)
    rw [heq]
    exact hu₀_cont
  · obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
    have hθ := hL.theta_pos
    have hL_lb : ∀ z u, -K ≤ L z u := fun z u => by
      have hnn : 0 ≤ θ / 4 * ‖u‖ ^ 2 := by positivity
      linarith [(hK z u).1]
    obtain ⟨M₀, _, hu₀_bdd⟩ := exists_abs_bound_of_periodic hu₀_cont hu₀_per
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      laxOleinikSemigroup_uniformContinuous_time hL hu₀_cont hu₀_per (ε / 2) (half_pos hε)
    let C : ℝ := θ⁻¹ + K
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min (min δ₁ t) (ε / (2 * C))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos ht_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    rw [Real.dist_eq]
    by_cases hyx : y = x
    · subst hyx; simpa using hε
    · let s : ℝ := dist y x
      have hs_pos : 0 < s := dist_pos.mpr hyx
      have hs_lt_t : s < t :=
        lt_of_lt_of_le (lt_of_lt_of_le hy (min_le_left _ _)) (min_le_right _ _)
      have hs_lt_δ₁ : s < δ₁ :=
        lt_of_lt_of_le (lt_of_lt_of_le hy (min_le_left _ _)) (min_le_left _ _)
      have hs_lt_eps : s < ε / (2 * C) := lt_of_lt_of_le hy (min_le_right _ _)
      have hts_nn : 0 ≤ t - s := by linarith
      have hstep : ∀ a b : EuclideanSpace ℝ (Fin n), dist b a = s →
          laxOleinikSemigroup L t u₀ b - laxOleinikSemigroup L t u₀ a ≤ C * s + ε / 2 := by
        intro a b hab
        have ht_eq : t = s + (t - s) := by ring
        rw [ht_eq, laxOleinikSemigroup_add hL hu₀_cont hu₀_per hs_pos.le hts_nn b]
        obtain ⟨Bts, hBts⟩ := cauchyValue_bdd_of_bdd hL hu₀_bdd hts_nn
        -- Test with constant velocity ω(r) = s⁻¹ • (b - a)
        let ω : ℝ → EuclideanSpace ℝ (Fin n) := fun _ => s⁻¹ • (b - a)
        have hpath_ω : ∀ r, path b s ω r = b + (r - s) • (s⁻¹ • (b - a)) := fun r => by
          unfold path ω
          rw [intervalIntegral.integral_const]
        have hpath_0 : path b s ω 0 = a := by
          rw [hpath_ω 0, zero_sub, smul_smul, neg_mul, mul_inv_cancel₀ (ne_of_gt hs_pos),
            neg_one_smul]
          abel
        have hω_adm : CauchyAdmissible L b s ω := by
          refine ⟨intervalIntegrable_const, ?_⟩
          have hcont : Continuous (fun r => L (path b s ω r) (ω r)) := by
            simp_rw [hpath_ω]
            exact hL.continuous_L.comp
              ((continuous_const.add
                ((continuous_id.sub continuous_const).smul continuous_const)).prodMk
                continuous_const)
          exact hcont.intervalIntegrable 0 s
        have hle := cauchyValue_le_action hL_lb (fun z => (abs_le.mp (hBts z)).1) hs_pos.le hω_adm
        unfold cauchyAction at hle
        rw [hpath_0] at hle
        have hnorm_ω : ∀ r, ‖ω r‖ = 1 := fun r => by
          dsimp [ω]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, ← dist_eq_norm, hab]
          exact inv_mul_cancel₀ (ne_of_gt hs_pos)
        have hint_le : (∫ r in (0 : ℝ)..s, L (path b s ω r) (ω r)) ≤ C * s := by
          have h1 := intervalIntegral.integral_mono_on hs_pos.le hω_adm.2
            (intervalIntegrable_const (c := C)) (fun r _ => by
              have h2 := (hK (path b s ω r) (ω r)).2
              rw [hnorm_ω r, one_pow, mul_one] at h2
              exact h2)
          simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h1
        have htime :
            |laxOleinikSemigroup L (t - s) u₀ a - laxOleinikSemigroup L t u₀ a| ≤ ε / 2 := by
          have hbdd_sup : BddAbove (Set.range fun z : EuclideanSpace ℝ (Fin n) =>
              |laxOleinikSemigroup L (t - s) u₀ z - laxOleinikSemigroup L t u₀ z|) := by
            obtain ⟨Bt, hBt⟩ := cauchyValue_bdd_of_bdd hL hu₀_bdd ht_pos.le
            refine ⟨Bts + Bt, ?_⟩
            rintro _ ⟨z, rfl⟩
            dsimp only [laxOleinikSemigroup]
            exact (abs_sub _ _).trans (by linarith [hBts z, hBt z])
          have hsup := hδ₁ (t - s) hts_nn t ht_pos.le (by
            have : (t - s) - t = -s := by ring
            rw [this, abs_neg, abs_of_pos hs_pos]
            exact hs_lt_δ₁)
          exact (le_ciSup hbdd_sup a).trans hsup
        have htime' :
            laxOleinikSemigroup L (t - s) u₀ a ≤ laxOleinikSemigroup L t u₀ a + ε / 2 := by
          linarith [(abs_le.mp htime).2]
        change cauchyValue L (fun z => cauchyValue L u₀ z (t - s)) b s -
            cauchyValue L u₀ a (s + (t - s)) ≤ C * s + ε / 2
        rw [← ht_eq]
        dsimp only [laxOleinikSemigroup] at htime'
        linarith
      have h1 := hstep x y rfl
      have h2 := hstep y x (dist_comm x y)
      have hCs : C * s < ε / 2 := by
        have h := mul_lt_mul_of_pos_left hs_lt_eps hC_pos
        have heq : C * (ε / (2 * C)) = ε / 2 := by field_simp [ne_of_gt hC_pos]
        linarith
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩

end PDEBase.Control
