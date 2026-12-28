/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.ActionValueBasics
import PDEBase.Spec.Control.CauchyValue

/-!
# Cauchy Value Function and Dynamic Programming Principle

This file formalizes Definition 2.22 (`chapter2-HJ.tex`, lines 750–754) and Theorem 2.24
(`CauchyDPP`, `chapter2-HJ.tex`, lines 764–770; proof lines 774–814) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

We reuse `PDEBase.Control.path` from `PDEBase.Control.ActionValueBasics`: for a velocity
`ω ∈ L¹([0, t])`, `path x t ω r = x + ∫ σ in t..r, ω σ` is the absolutely continuous path on
`[0, t]` ending at `path x t ω t = x` with a.e. derivative `ω`.

Because `PDEBase.Control.value` and `PDEBase.Control.value_dpp` require the `IsTonelli`
power-growth hypotheses (`r > 1`, `L^r` velocities, and Lipschitz `L` and `g`), whereas Tran's
setting only assumes a bounded-below Lagrangian (such as
`PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`, bounded below by Lemma 2.20) and a bounded-below
initial cost `u₀`, we prove the Cauchy dynamic programming principle directly by Tran's
path-concatenation argument.

`CauchyAdmissible`, `cauchyAction` and `cauchyValue` are defined in
`PDEBase.Spec.Control.CauchyValue`, and `path` in `PDEBase.Spec.Control.Path`.

## Main declarations

* `PDEBase.Control.CauchyAdmissible`: `L¹` velocity on `[0, t]` with integrable Lagrangian along
  `path x t ω`.
* `PDEBase.Control.cauchyAction`: `∫ r in 0..t, L (path x t ω r) (ω r) + u₀ (path x t ω 0)`.
* `PDEBase.Control.cauchyValue`: Definition 2.22, the infimum of `cauchyAction` over admissible
  velocities.
* `PDEBase.Control.cauchyAdmissible_zero`: the zero velocity is always admissible.
* `PDEBase.Control.cauchyValue_bddBelow`, `PDEBase.Control.cauchyValue_le_action`: non-vacuity and
  lower bound on the action set.
* `PDEBase.Control.cauchyValue_zero`: `cauchyValue L u₀ x 0 = u₀ x`.
* `PDEBase.Control.cauchyAction_split`: splitting an admissible velocity and its action at `s`.
* `PDEBase.Control.cauchyAction_concat`: concatenating two admissible velocities at `s`.
* `PDEBase.Control.cauchyValue_dpp`: Theorem 2.24, Dynamic Programming Principle.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

/-! ### Basic properties and lower bounds -/

/-- The constant zero velocity is `CauchyAdmissible` for every `L`, `x`, and `t`. -/
theorem cauchyAdmissible_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    CauchyAdmissible L x t 0 := by
  refine ⟨intervalIntegrable_const, ?_⟩
  have hpath : ∀ r, path x t (0 : ℝ → EuclideanSpace ℝ (Fin n)) r = x := fun r => by
    simp [path]
  simp only [hpath, Pi.zero_apply]
  exact intervalIntegrable_const

/-- For `t ≥ 0`, if `L` is bounded below by `cL` and `u₀` is bounded below by `m₀`, then the
admissible action set is bounded below by `cL * t + m₀`, so `cauchyValue` is a genuine infimum. -/
theorem cauchyValue_bddBelow {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {cL m₀ : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hu₀_lb : ∀ z, m₀ ≤ u₀ z)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω} := by
  refine ⟨cL * t + m₀, ?_⟩
  rintro r ⟨ω, hω, rfl⟩
  unfold cauchyAction
  have hint_lb : cL * t ≤ ∫ τ in (0 : ℝ)..t, L (path x t ω τ) (ω τ) := by
    have h := intervalIntegral.integral_mono_on ht intervalIntegrable_const hω.2
      fun τ _ => hL_lb (path x t ω τ) (ω τ)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hu₀ := hu₀_lb (path x t ω 0)
  linarith

/-- For `t ≥ 0` and bounded-below `L`, `u₀`, `cauchyValue L u₀ x t ≤ cauchyAction L u₀ x t ω` for
every admissible velocity `ω`. -/
theorem cauchyValue_le_action {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {cL m₀ : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hu₀_lb : ∀ z, m₀ ≤ u₀ z)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hω : CauchyAdmissible L x t ω) :
    cauchyValue L u₀ x t ≤ cauchyAction L u₀ x t ω :=
  csInf_le (cauchyValue_bddBelow hL_lb hu₀_lb x ht) ⟨ω, hω, rfl⟩

/-- At `t = 0`, `cauchyValue L u₀ x 0 = u₀ x`. -/
theorem cauchyValue_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyValue L u₀ x 0 = u₀ x := by
  have hset : {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x 0 ω ∧ r = cauchyAction L u₀ x 0 ω} = {u₀ x} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ω, _, rfl⟩
      simp [cauchyAction, path]
    · rintro rfl
      exact ⟨0, cauchyAdmissible_zero L x 0, by simp [cauchyAction, path]⟩
  unfold cauchyValue
  rw [hset, csInf_singleton]

/-! ### Splitting and concatenating paths -/

private lemma path_restart_back {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {s t r : ℝ}
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hω : IntervalIntegrable ω volume 0 t)
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 ≤ r) (hrs : r ≤ s) :
    path (path x t ω s) s ω r = path x t ω r := by
  unfold path
  rw [add_assoc]
  have h1 : IntervalIntegrable ω volume t s :=
    (hω.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc hs le_rfl)).symm
  have h2 : IntervalIntegrable ω volume s r :=
    (hω.mono_set (by
      rw [uIcc_of_le hrs, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc hr hst)).symm
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Splitting an admissible velocity `ω` on `[0, t]` at `s ∈ [0, t]` yields an admissible velocity
on `[0, s]` ending at `path x t ω s`, and splits the action into the cost on `[s, t]` plus the
action on `[0, s]` (Tran, `chapter2-HJ.tex`, lines 801–806). -/
theorem cauchyAction_split {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hω : CauchyAdmissible L x t ω) :
    CauchyAdmissible L (path x t ω s) s ω ∧
      cauchyAction L u₀ x t ω =
        (∫ τ in s..t, L (path x t ω τ) (ω τ)) + cauchyAction L u₀ (path x t ω s) s ω := by
  have hω_0s : IntervalIntegrable ω volume 0 s :=
    hω.1.mono_set (by
      rw [uIcc_of_le hs, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc le_rfl hst)
  have hL_0s : IntervalIntegrable (fun τ => L (path x t ω τ) (ω τ)) volume 0 s :=
    hω.2.mono_set (by
      rw [uIcc_of_le hs, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc le_rfl hst)
  have hL_st : IntervalIntegrable (fun τ => L (path x t ω τ) (ω τ)) volume s t :=
    hω.2.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc hs le_rfl)
  have hcongr_0s : EqOn (fun τ => L (path (path x t ω s) s ω τ) (ω τ))
      (fun τ => L (path x t ω τ) (ω τ)) (Set.uIoc 0 s) := by
    intro τ hτ
    rw [Set.uIoc_of_le hs] at hτ
    dsimp only
    rw [path_restart_back hω.1 hs hst hτ.1.le hτ.2]
  have hL_sub : IntervalIntegrable (fun τ => L (path (path x t ω s) s ω τ) (ω τ)) volume 0 s :=
    hL_0s.congr fun τ hτ => (hcongr_0s hτ).symm
  refine ⟨⟨hω_0s, hL_sub⟩, ?_⟩
  unfold cauchyAction
  have hpath0 : path (path x t ω s) s ω 0 = path x t ω 0 :=
    path_restart_back hω.1 hs hst le_rfl hs
  have hint_eq : (∫ τ in (0 : ℝ)..s, L (path (path x t ω s) s ω τ) (ω τ)) =
      ∫ τ in (0 : ℝ)..s, L (path x t ω τ) (ω τ) :=
    intervalIntegral.integral_congr_ae (μ := volume)
      (Filter.Eventually.of_forall fun τ hτ => hcongr_0s hτ)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hL_0s hL_st
  rw [hpath0, hint_eq, ← hadj]
  ring

/-- Concatenating an admissible velocity `ω₁` on `[0, s]` ending at `path x t ω₂ s` with an
admissible velocity `ω₂` on `[0, t]` ending at `x` yields an admissible velocity on `[0, t]` whose
action equals the cost of `ω₂` on `[s, t]` plus the action of `ω₁` on `[0, s]`
(Tran, `chapter2-HJ.tex`, lines 776–790). -/
theorem cauchyAction_concat {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {ω₁ ω₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω₂ : CauchyAdmissible L x t ω₂)
    (hω₁ : CauchyAdmissible L (path x t ω₂ s) s ω₁) :
    CauchyAdmissible L x t (fun r => if r ≤ s then ω₁ r else ω₂ r) ∧
      cauchyAction L u₀ x t (fun r => if r ≤ s then ω₁ r else ω₂ r) =
        (∫ τ in s..t, L (path x t ω₂ τ) (ω₂ τ)) + cauchyAction L u₀ (path x t ω₂ s) s ω₁ := by
  let ωc : ℝ → EuclideanSpace ℝ (Fin n) := fun r => if r ≤ s then ω₁ r else ω₂ r
  have hωc_0s_eq : EqOn ωc ω₁ (Set.uIoc 0 s) := by
    intro τ hτ
    rw [Set.uIoc_of_le hs] at hτ
    simp [ωc, hτ.2]
  have hωc_st_eq : EqOn ωc ω₂ (Set.uIoc s t) := by
    intro τ hτ
    rw [Set.uIoc_of_le hst] at hτ
    simp [ωc, not_le.mpr hτ.1]
  have hωc_0s : IntervalIntegrable ωc volume 0 s :=
    hω₁.1.congr fun τ hτ => (hωc_0s_eq hτ).symm
  have hω₂_st : IntervalIntegrable ω₂ volume s t :=
    hω₂.1.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc hs le_rfl)
  have hωc_st : IntervalIntegrable ωc volume s t :=
    hω₂_st.congr fun τ hτ => (hωc_st_eq hτ).symm
  have hωc_0t : IntervalIntegrable ωc volume 0 t := hωc_0s.trans hωc_st
  -- Path agreement on [s, t]
  have hpath_st : ∀ r, s ≤ r → r ≤ t → path x t ωc r = path x t ω₂ r := by
    intro r hsr hrt
    unfold path
    congr 1
    rw [intervalIntegral.integral_symm r t, intervalIntegral.integral_symm r t]
    congr 1
    refine intervalIntegral.integral_congr_ae (μ := volume)
      (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [Set.uIoc_of_le hrt] at hτ
    have hτs : ¬ τ ≤ s := not_le.mpr (lt_of_le_of_lt hsr hτ.1)
    simp [ωc, hτs]
  -- Path agreement on [0, s]
  have hpath_0s : ∀ r, 0 ≤ r → r ≤ s → path x t ωc r = path (path x t ω₂ s) s ω₁ r := by
    intro r hr hrs
    rw [← path_restart_back hωc_0t hs hst hr hrs, hpath_st s le_rfl hst]
    unfold path
    congr 1
    rw [intervalIntegral.integral_symm r s, intervalIntegral.integral_symm r s]
    congr 1
    refine intervalIntegral.integral_congr_ae (μ := volume)
      (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [Set.uIoc_of_le hrs] at hτ
    simp [ωc, hτ.2]
  -- Lagrangian agreement on (0, s] and (s, t]
  have hL_0s_eq : EqOn (fun τ => L (path x t ωc τ) (ωc τ))
      (fun τ => L (path (path x t ω₂ s) s ω₁ τ) (ω₁ τ)) (Set.uIoc 0 s) := by
    intro τ hτ
    rw [Set.uIoc_of_le hs] at hτ
    dsimp only
    rw [hpath_0s τ hτ.1.le hτ.2]
    simp [ωc, hτ.2]
  have hL_st_eq : EqOn (fun τ => L (path x t ωc τ) (ωc τ))
      (fun τ => L (path x t ω₂ τ) (ω₂ τ)) (Set.uIoc s t) := by
    intro τ hτ
    rw [Set.uIoc_of_le hst] at hτ
    dsimp only
    rw [hpath_st τ hτ.1.le hτ.2]
    simp [ωc, not_le.mpr hτ.1]
  have hL₂_st : IntervalIntegrable (fun τ => L (path x t ω₂ τ) (ω₂ τ)) volume s t :=
    hω₂.2.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc hs le_rfl)
  have hLc_0s : IntervalIntegrable (fun τ => L (path x t ωc τ) (ωc τ)) volume 0 s :=
    hω₁.2.congr fun τ hτ => (hL_0s_eq hτ).symm
  have hLc_st : IntervalIntegrable (fun τ => L (path x t ωc τ) (ωc τ)) volume s t :=
    hL₂_st.congr fun τ hτ => (hL_st_eq hτ).symm
  have hLc_0t : IntervalIntegrable (fun τ => L (path x t ωc τ) (ωc τ)) volume 0 t :=
    hLc_0s.trans hLc_st
  refine ⟨⟨hωc_0t, hLc_0t⟩, ?_⟩
  change cauchyAction L u₀ x t ωc = _
  unfold cauchyAction
  have hadj := intervalIntegral.integral_add_adjacent_intervals hLc_0s hLc_st
  have hint_0s : (∫ τ in (0 : ℝ)..s, L (path x t ωc τ) (ωc τ)) =
      ∫ τ in (0 : ℝ)..s, L (path (path x t ω₂ s) s ω₁ τ) (ω₁ τ) :=
    intervalIntegral.integral_congr_ae (μ := volume)
      (Filter.Eventually.of_forall fun τ hτ => hL_0s_eq hτ)
  have hint_st : (∫ τ in s..t, L (path x t ωc τ) (ωc τ)) =
      ∫ τ in s..t, L (path x t ω₂ τ) (ω₂ τ) :=
    intervalIntegral.integral_congr_ae (μ := volume)
      (Filter.Eventually.of_forall fun τ hτ => hL_st_eq hτ)
  rw [← hadj, hint_0s, hint_st, hpath_0s 0 le_rfl hs]
  ring

/-! ### Dynamic Programming Principle (Theorem 2.24) -/

/-- **Theorem 2.24 (Dynamic Programming Principle)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `CauchyDPP`, `chapter2-HJ.tex`, lines 764–770; proof lines 774–814):

For every `x ∈ ℝⁿ` and `0 ≤ s ≤ t`, if `L` and `u₀` are bounded below, then
`u(x, t) = inf { ∫_s^t L(γ(τ), γ'(τ)) dτ + u(γ(s), s) : γ(t) = x, γ' admissible on [0, t] }`. -/
theorem cauchyValue_dpp {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {cL m₀ : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hu₀_lb : ∀ z, m₀ ≤ u₀ z)
    (x : EuclideanSpace ℝ (Fin n)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cauchyValue L u₀ x t =
      sInf {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L x t ω ∧
        r = (∫ τ in s..t, L (path x t ω τ) (ω τ)) +
            cauchyValue L u₀ (path x t ω s) s} := by
  have ht : 0 ≤ t := hs.trans hst
  let S_lhs : Set ℝ := {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
    CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω}
  let S_rhs : Set ℝ := {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
    CauchyAdmissible L x t ω ∧
    r = (∫ τ in s..t, L (path x t ω τ) (ω τ)) + cauchyValue L u₀ (path x t ω s) s}
  have hne_lhs : S_lhs.Nonempty := ⟨cauchyAction L u₀ x t 0, 0, cauchyAdmissible_zero L x t, rfl⟩
  have hne_rhs : S_rhs.Nonempty := ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
  have hbdd_rhs : BddBelow S_rhs := by
    refine ⟨cL * t + m₀, ?_⟩
    rintro r ⟨ω, hω, rfl⟩
    have hL_st : IntervalIntegrable (fun τ => L (path x t ω τ) (ω τ)) volume s t :=
      hω.2.mono_set (by rw [uIcc_of_le hst, uIcc_of_le ht]; exact Icc_subset_Icc hs le_rfl)
    have h1 : cL * (t - s) ≤ ∫ τ in s..t, L (path x t ω τ) (ω τ) := by
      have h := intervalIntegral.integral_mono_on hst intervalIntegrable_const hL_st
        fun τ _ => hL_lb (path x t ω τ) (ω τ)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    have hne_s : {r : ℝ | ∃ ω₁ : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L (path x t ω s) s ω₁ ∧
        r = cauchyAction L u₀ (path x t ω s) s ω₁}.Nonempty :=
      ⟨_, 0, cauchyAdmissible_zero L (path x t ω s) s, rfl⟩
    have h2 : cL * s + m₀ ≤ cauchyValue L u₀ (path x t ω s) s := by
      refine le_csInf hne_s ?_
      rintro _ ⟨ω₁, hω₁, rfl⟩
      unfold cauchyAction
      have h := intervalIntegral.integral_mono_on hs intervalIntegrable_const hω₁.2
        fun τ _ => hL_lb (path (path x t ω s) s ω₁ τ) (ω₁ τ)
      have h1' : cL * s ≤ ∫ τ in (0 : ℝ)..s, L (path (path x t ω s) s ω₁ τ) (ω₁ τ) := by
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
      have hu₀ := hu₀_lb (path (path x t ω s) s ω₁ 0)
      linarith
    linarith
  apply le_antisymm
  · -- Direction 1 (Tran lines 775–798): LHS ≤ RHS
    refine le_csInf hne_rhs ?_
    rintro _ ⟨ω₂, hω₂, rfl⟩
    have hne_s : {r : ℝ | ∃ ω₁ : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L (path x t ω₂ s) s ω₁ ∧
        r = cauchyAction L u₀ (path x t ω₂ s) s ω₁}.Nonempty :=
      ⟨_, 0, cauchyAdmissible_zero L (path x t ω₂ s) s, rfl⟩
    have hsub : cauchyValue L u₀ x t - (∫ τ in s..t, L (path x t ω₂ τ) (ω₂ τ)) ≤
        cauchyValue L u₀ (path x t ω₂ s) s := by
      refine le_csInf hne_s ?_
      rintro _ ⟨ω₁, hω₁, rfl⟩
      obtain ⟨hcat_adm, hcat_eq⟩ := cauchyAction_concat (u₀ := u₀) hs hst hω₂ hω₁
      have hle := cauchyValue_le_action hL_lb hu₀_lb ht hcat_adm
      rw [hcat_eq] at hle
      linarith
    linarith
  · -- Direction 2 (Tran lines 801–813): RHS ≤ LHS
    refine le_csInf hne_lhs ?_
    rintro _ ⟨ω, hω, rfl⟩
    obtain ⟨hsub_adm, hsplit_eq⟩ := cauchyAction_split (u₀ := u₀) hs hst hω
    have hval_le : cauchyValue L u₀ (path x t ω s) s ≤ cauchyAction L u₀ (path x t ω s) s ω :=
      cauchyValue_le_action hL_lb hu₀_lb hs hsub_adm
    have hrhs_le : sInf S_rhs ≤
        (∫ τ in s..t, L (path x t ω τ) (ω τ)) + cauchyValue L u₀ (path x t ω s) s :=
      csInf_le hbdd_rhs ⟨ω, hω, rfl⟩
    linarith

end PDEBase.Control
