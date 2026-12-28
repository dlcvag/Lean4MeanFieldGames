/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.DifferentialGame

/-!
# The Dynamic Programming Principle for Differential Games

This file formalizes Theorem 3.8 (the dynamic programming principle for the lower and upper
values of a two-player zero-sum differential game, `chapter3-HJ.tex`, lines 252–351) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, and the Lipschitz continuity
in time of Proposition 3.9 (`prop:bound upper lower values`, statement lines 357–374,
Exercise 36, lines 514–516).

## Main declarations

* `PDEBase.Control.lowerGameValue_dpp`, `PDEBase.Control.upperGameValue_dpp`: Theorem 3.8.
* `PDEBase.Control.lowerGameValue_lipschitz_time`,
  `PDEBase.Control.upperGameValue_lipschitz_time`: Lipschitz continuity of `V`, `U` in `t`
  (Exercise 36).
* `PDEBase.Control.lowerGameValue_lipschitz`, `PDEBase.Control.upperGameValue_lipschitz`:
  the joint estimate in `(t, x)`.

The proof of the principle for `V` follows the book: a nearly optimal strategy on `[t, t + σ)` is
glued with nearly optimal strategies for the points reached at time `t + σ`, and conversely a
nearly optimal strategy is restricted to `[t + σ, T]` after fixing a control on `[t, t + σ)`.
The principle for `U` is obtained from the one for `V` by exchanging the two players and the sign
of the payoff.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Control

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Restriction, flow and splitting of trajectories and payoffs -/

section Gluing

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}

private lemma isGameTrajectory_restrict {t T s : ℝ} {x : E n} {a : ℝ → A} {b : ℝ → B}
    {y : ℝ → E n} (hy : IsGameTrajectory f t T x a b y) (hsT : s ≤ T) :
    IsGameTrajectory f t s x a b y :=
  ⟨hy.1.mono (Set.Icc_subset_Icc_right hsT), fun r hr => hy.2.1 r ⟨hr.1, hr.2.trans hsT⟩,
    fun r hr => hy.2.2 r ⟨hr.1, hr.2.trans hsT⟩⟩

/-- A trajectory on `[t, T]` restricts to the trajectory on `[t, s]`, for `s ≤ T`. -/
private lemma gameTrajectory_eq_of_le (hdata : IsGameData f h g C) {t s T : ℝ}
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) {a : ℝ → A} {b : ℝ → B}
    (ha : Measurable a) (hb : Measurable b) {τ : ℝ} (hτ : τ ∈ Set.Icc t s) :
    gameTrajectory f t T x a b τ = gameTrajectory f t s x a b τ :=
  (gameTrajectory_exists_unique hdata hts x ha hb).2 _
    (isGameTrajectory_restrict (gameTrajectory_exists_unique hdata (hts.trans hsT) x ha hb).1 hsT)
    τ hτ

/-- Flow property: after time `s` the trajectory from `x` at `t` is the trajectory started at
`y(s)` at time `s`. -/
private lemma gameTrajectory_flow (hdata : IsGameData f h g C) {t s T : ℝ}
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) {a : ℝ → A} {b : ℝ → B}
    (ha : Measurable a) (hb : Measurable b) {τ : ℝ} (hτ : τ ∈ Set.Icc s T) :
    gameTrajectory f t T x a b τ =
      gameTrajectory f s T (gameTrajectory f t T x a b s) a b τ := by
  have hy := (gameTrajectory_exists_unique hdata (hts.trans hsT) x ha hb).1
  have hsub : ∀ r ∈ Set.Icc s T, IntervalIntegrable
      (fun τ => f (gameTrajectory f t T x a b τ) (a τ) (b τ)) volume s r := fun r hr =>
    (hy.2.1 r ⟨hts.trans hr.1, hr.2⟩).mono_set (by
      rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le (hts.trans hr.1)]
      exact Set.Icc_subset_Icc hts le_rfl)
  have hspec : IsGameTrajectory f s T (gameTrajectory f t T x a b s) a b
      (gameTrajectory f t T x a b) := by
    refine ⟨hy.1.mono (Set.Icc_subset_Icc_left hts), hsub, fun r hr => ?_⟩
    have h1 := hy.2.2 r ⟨hts.trans hr.1, hr.2⟩
    have h2 := hy.2.2 s ⟨hts, hsT⟩
    rw [h1, h2, add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (hy.2.1 s ⟨hts, hsT⟩) (hsub r hr)]
  exact (gameTrajectory_exists_unique hdata hsT _ ha hb).2 _ hspec τ hτ

private lemma intervalIntegrable_h (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : E n)
    {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b) :
    IntervalIntegrable (fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) volume t T := by
  have hy := (gameTrajectory_exists_unique hdata htT x ha hb).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT]
  have hy_aem : AEMeasurable (gameTrajectory f t T x a b) (volume.restrict (Set.Ioc t T)) :=
    ((hy.1.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hab_aem : AEMeasurable (fun s => (a s, b s)) (volume.restrict (Set.Ioc t T)) :=
    (ha.prodMk hb).aemeasurable
  have hcomp : AEStronglyMeasurable
      (fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) (volume.restrict (Set.Ioc t T)) :=
    (hdata.h_cont.measurable.comp_aemeasurable (hy_aem.prodMk hab_aem)).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Set.Ioc t T)) := ⟨by simp [Real.volume_Ioc]⟩
  exact Integrable.of_bound hcomp C (Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs]; exact hdata.h_bound _ _ _)

/-- Splitting the payoff at an intermediate time `s`. -/
private lemma gamePayoff_split (hdata : IsGameData f h g C) {t s T : ℝ}
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) {a : ℝ → A} {b : ℝ → B}
    (ha : Measurable a) (hb : Measurable b) :
    gamePayoff f h g t T x a b =
      (∫ τ in t..s, h (gameTrajectory f t T x a b τ) (a τ) (b τ)) +
        gamePayoff f h g s T (gameTrajectory f t T x a b s) a b := by
  have hi := intervalIntegrable_h hdata (hts.trans hsT) x ha hb
  have hi₁ : IntervalIntegrable
      (fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) volume t s :=
    hi.mono_set (by
      rw [Set.uIcc_of_le hts, Set.uIcc_of_le (hts.trans hsT)]
      exact Set.Icc_subset_Icc le_rfl hsT)
  have hi₂ : IntervalIntegrable
      (fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) volume s T :=
    hi.mono_set (by
      rw [Set.uIcc_of_le hsT, Set.uIcc_of_le (hts.trans hsT)]
      exact Set.Icc_subset_Icc hts le_rfl)
  have h2 : ∫ τ in s..T, h (gameTrajectory f s T (gameTrajectory f t T x a b s) a b τ)
      (a τ) (b τ) = ∫ τ in s..T, h (gameTrajectory f t T x a b τ) (a τ) (b τ) :=
    intervalIntegral.integral_congr fun τ hτ => by
      rw [Set.uIcc_of_le hsT] at hτ
      rw [← gameTrajectory_flow hdata hts hsT x ha hb hτ]
  unfold gamePayoff
  dsimp only
  rw [h2, ← gameTrajectory_flow hdata hts hsT x ha hb ⟨hsT, le_rfl⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  ring

/-- Trajectories on `[t, s]` depend on the controls only up to a.e. equality on `[t, s)`. -/
private lemma gameTrajectory_congr_ae_of_le (hdata : IsGameData f h g C) {t s T : ℝ}
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) {a₁ a₂ : ℝ → A} {b₁ b₂ : ℝ → B}
    (ha₁ : Measurable a₁) (ha₂ : Measurable a₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (ha_ae : a₁ =ᵐ[volume.restrict (Set.Ico t s)] a₂)
    (hb_ae : b₁ =ᵐ[volume.restrict (Set.Ico t s)] b₂) :
    ∀ τ ∈ Set.Icc t s,
      gameTrajectory f t T x a₁ b₁ τ = gameTrajectory f t T x a₂ b₂ τ := fun τ hτ => by
  rw [gameTrajectory_eq_of_le hdata hts hsT x ha₁ hb₁ hτ,
    gameTrajectory_congr_ae hdata hts x ha₁ ha₂ hb₁ hb₂ ha_ae hb_ae τ hτ,
    ← gameTrajectory_eq_of_le hdata hts hsT x ha₂ hb₂ hτ]

/-- The `h`-integral over `[t, s]` is unchanged when the trajectory agrees on `[t, s]` and the
controls agree a.e. on `[t, s)`. -/
private lemma integral_h_congr {t s : ℝ} (hts : t ≤ s) {y₁ y₂ : ℝ → E n}
    {a₁ a₂ : ℝ → A} {b₁ b₂ : ℝ → B}
    (hy : ∀ τ ∈ Set.Icc t s, y₁ τ = y₂ τ)
    (ha : a₁ =ᵐ[volume.restrict (Set.Ico t s)] a₂)
    (hb : b₁ =ᵐ[volume.restrict (Set.Ico t s)] b₂) :
    ∫ τ in t..s, h (y₁ τ) (a₁ τ) (b₁ τ) = ∫ τ in t..s, h (y₂ τ) (a₂ τ) (b₂ τ) := by
  have ha' : a₁ =ᵐ[volume.restrict (Set.Ioc t s)] a₂ := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc] at ha
  have hb' : b₁ =ᵐ[volume.restrict (Set.Ioc t s)] b₂ := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc] at hb
  rw [intervalIntegral.integral_of_le hts, intervalIntegral.integral_of_le hts]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp ha',
    (ae_restrict_iff' measurableSet_Ioc).mp hb'] with τ hτa hτb hτ
  rw [hy τ ⟨hτ.1.le, hτ.2⟩, hτa hτ, hτb hτ]

private lemma abs_integral_h_le (hdata : IsGameData f h g C) {t s : ℝ} (hts : t ≤ s)
    (y : ℝ → E n) (a : ℝ → A) (b : ℝ → B) :
    |∫ τ in t..s, h (y τ) (a τ) (b τ)| ≤ C * (s - t) := by
  have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun τ => h (y τ) (a τ) (b τ)) (a := t) (b := s) (C := C)
    fun τ _ => by rw [Real.norm_eq_abs]; exact hdata.h_bound _ _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts)] at hbnd
  exact hbnd

end Gluing

/-! ### Non-anticipating strategies: restriction and gluing -/

section Strategies

private lemma isNonAnticipating_mono_right {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {t s T : ℝ} (hsT : s ≤ T) {α : (ℝ → Q) → (ℝ → P)} (hα : IsNonAnticipating t T α) :
    IsNonAnticipating t s α :=
  ⟨hα.1, fun b₁ b₂ h₁ h₂ r hr hae => hα.2 b₁ b₂ h₁ h₂ r ⟨hr.1, hr.2.trans hsT⟩ hae⟩

private lemma spliceControl_ae_left {P : Type*} {t s : ℝ} (u v : ℝ → P) :
    spliceControl s u v =ᵐ[volume.restrict (Set.Ico t s)] u := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
  exact Eventually.of_forall fun τ hτ => by simp [spliceControl, hτ.2]

private lemma spliceControl_ae_right {P : Type*} {s T : ℝ} (u v : ℝ → P) :
    spliceControl s u v =ᵐ[volume.restrict (Set.Ico s T)] v := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
  exact Eventually.of_forall fun τ hτ => by simp [spliceControl, not_lt.mpr hτ.1]

/-- Gluing strategies where the second one depends on the control through a parameter `ζ q`
that is determined by the control on `[t, s)`. -/
private lemma isNonAnticipating_splice_dep {P Q Z : Type*} [MeasurableSpace P]
    [MeasurableSpace Q] {t s T : ℝ} (hts : t ≤ s) (hsT : s ≤ T)
    {δ : (ℝ → Q) → (ℝ → P)} {γ : Z → (ℝ → Q) → (ℝ → P)} {ζ : (ℝ → Q) → Z}
    (hδ : IsNonAnticipating t T δ) (hγ : ∀ z, IsNonAnticipating s T (γ z))
    (hζ : ∀ q₁ q₂ : ℝ → Q, Measurable q₁ → Measurable q₂ →
      q₁ =ᵐ[volume.restrict (Set.Ico t s)] q₂ → ζ q₁ = ζ q₂) :
    IsNonAnticipating t T (fun q => spliceControl s (δ q) (γ (ζ q) q)) := by
  refine ⟨fun q hq => measurable_spliceControl (hδ.1 q hq) ((hγ _).1 q hq),
    fun q₁ q₂ hq₁ hq₂ r hr hae => ?_⟩
  show spliceControl s (δ q₁) (γ (ζ q₁) q₁) =ᵐ[volume.restrict (Set.Ico t r)]
    spliceControl s (δ q₂) (γ (ζ q₂) q₂)
  rcases le_total r s with hle | hge
  · have h1 := hδ.2 q₁ q₂ hq₁ hq₂ r ⟨hr.1, hle.trans hsT⟩ hae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico] at h1 ⊢
    filter_upwards [h1] with τ hτ hτ_mem
    have hlt : τ < s := lt_of_lt_of_le hτ_mem.2 hle
    simp only [spliceControl, hlt, ↓reduceIte]
    exact hτ hτ_mem
  · have hae₁ : q₁ =ᵐ[volume.restrict (Set.Ico t s)] q₂ :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ico_subset_Ico_right hge) hae
    have hae₂ : q₁ =ᵐ[volume.restrict (Set.Ico s r)] q₂ :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ico_subset_Ico_left hts) hae
    have hz := hζ q₁ q₂ hq₁ hq₂ hae₁
    rw [hz]
    have h1 := hδ.2 q₁ q₂ hq₁ hq₂ s ⟨hts, hsT⟩ hae₁
    have h2 := (hγ (ζ q₂)).2 q₁ q₂ hq₁ hq₂ r ⟨hge, hr.2⟩ hae₂
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico] at h1 h2 ⊢
    filter_upwards [h1, h2] with τ hτ₁ hτ₂ hτ_mem
    by_cases hlt : τ < s
    · simp only [spliceControl, hlt, ↓reduceIte]
      exact hτ₁ ⟨hτ_mem.1, hlt⟩
    · simp only [spliceControl, hlt, ↓reduceIte]
      exact hτ₂ ⟨not_lt.mp hlt, hτ_mem.2⟩

/-- Restricting a strategy to `[s, T]` after fixing the control `q₁` before `s`. -/
private lemma isNonAnticipating_comp_splice {P Q : Type*} [MeasurableSpace P]
    [MeasurableSpace Q] {t s T : ℝ} (hts : t ≤ s) (_hsT : s ≤ T)
    {β : (ℝ → Q) → (ℝ → P)} (hβ : IsNonAnticipating t T β) {q₁ : ℝ → Q}
    (hq₁ : Measurable q₁) :
    IsNonAnticipating s T (fun q => β (spliceControl s q₁ q)) := by
  refine ⟨fun q hq => hβ.1 _ (measurable_spliceControl hq₁ hq),
    fun q₂ q₃ hq₂ hq₃ r hr hae => ?_⟩
  have hsp : spliceControl s q₁ q₂ =ᵐ[volume.restrict (Set.Ico t r)] spliceControl s q₁ q₃ := by
    have hae' := (ae_restrict_iff' measurableSet_Ico).mp hae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
    filter_upwards [hae'] with τ hτ hτ_mem
    by_cases hlt : τ < s
    · simp [spliceControl, hlt]
    · simp only [spliceControl, hlt, ↓reduceIte]
      exact hτ ⟨not_lt.mp hlt, hτ_mem.2⟩
  have h1 := hβ.2 _ _ (measurable_spliceControl hq₁ hq₂) (measurable_spliceControl hq₁ hq₃) r
    ⟨hts.trans hr.1, hr.2⟩ hsp
  exact ae_restrict_of_ae_restrict_of_subset (Set.Ico_subset_Ico_left hts) h1

end Strategies

/-! ### The dynamic programming principle for `V` -/

/-- The quantity inside the supremum of the dynamic programming principle for `V`. -/
private def dppLower {n : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : E n → A → B → E n) (h : E n → A → B → ℝ) (g : E n → ℝ)
    (T t s : ℝ) (x : E n) (β : (ℝ → A) → (ℝ → B)) (a : ℝ → A) : ℝ :=
  (∫ τ in t..s, h (gameTrajectory f t T x a (β a) τ) (a τ) (β a τ)) +
    lowerGameValue f h g T s (gameTrajectory f t T x a (β a) s)

/-- The set whose infimum is the right-hand side of the dynamic programming principle for `V`. -/
private def dppLowerSet {n : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : E n → A → B → E n) (h : E n → A → B → ℝ) (g : E n → ℝ)
    (T t s : ℝ) (x : E n) : Set ℝ :=
  {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
    r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a}}

section DPP

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}

private lemma lower_inner_props (hdata : IsGameData f h g C) {t T : ℝ} (htT : t ≤ T) (x : E n)
    {β : (ℝ → A) → (ℝ → B)} (hβ : IsNonAnticipating t T β) :
    {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)}.Nonempty ∧
      BddAbove {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)} := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨⟨_, fun _ => a₀, measurable_const, rfl⟩, C * (T - t) + C, ?_⟩
  rintro c ⟨a, ha, rfl⟩
  exact (abs_le.mp (abs_gamePayoff_le hdata htT x ha (hβ.1 a ha))).2

private lemma le_sSup_inner (hdata : IsGameData f h g C) {t T : ℝ} (htT : t ≤ T) (x : E n)
    {β : (ℝ → A) → (ℝ → B)} (hβ : IsNonAnticipating t T β) {a : ℝ → A} (ha : Measurable a) :
    gamePayoff f h g t T x a (β a) ≤
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)} :=
  le_csSup (lower_inner_props hdata htT x hβ).2 ⟨a, ha, rfl⟩

private lemma lowerGameValue_le_sSup (hdata : IsGameData f h g C) {t T : ℝ} (htT : t ≤ T)
    (x : E n) {β : (ℝ → A) → (ℝ → B)} (hβ : IsNonAnticipating t T β) :
    lowerGameValue f h g T t x ≤
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)} := by
  unfold lowerGameValue
  refine csInf_le ⟨-(C * (T - t) + C), ?_⟩ ⟨β, hβ, rfl⟩
  rintro r ⟨β', hβ', rfl⟩
  obtain ⟨⟨c, a, ha, rfl⟩, hbdd⟩ := lower_inner_props hdata htT x hβ'
  exact (abs_le.mp (abs_gamePayoff_le hdata htT x ha (hβ'.1 a ha))).1.trans
    (le_csSup hbdd ⟨a, ha, rfl⟩)

private lemma lowerGameValue_exists_lt {t T : ℝ} (x : E n) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)} <
        lowerGameValue f h g T t x + ε := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hne : {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
      r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)}}.Nonempty :=
    ⟨_, fun _ => fun _ => b₀, isNonAnticipating_const t T b₀, rfl⟩
  obtain ⟨r, ⟨β, hβ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne
    (show sInf {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
      r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)}} <
        lowerGameValue f h g T t x + ε by unfold lowerGameValue; linarith)
  exact ⟨β, hβ, hr⟩

private lemma abs_dppLower_le (hdata : IsGameData f h g C) {t s T : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) (β : (ℝ → A) → (ℝ → B)) (a : ℝ → A) :
    |dppLower f h g T t s x β a| ≤ C * (s - t) + C * (T + 1) := by
  unfold dppLower
  have h1 := abs_integral_h_le (h := h) hdata hts (gameTrajectory f t T x a (β a)) a (β a)
  have h2 := abs_lowerGameValue_le hdata (ht0.trans hts) hsT
    (gameTrajectory f t T x a (β a) s)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma dppSet_props (hdata : IsGameData f h g C) {t s T : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) (β : (ℝ → A) → (ℝ → B)) :
    {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a}.Nonempty ∧
      BddAbove {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a} ∧
      -(C * (s - t) + C * (T + 1)) ≤
        sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a} ∧
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a} ≤
        C * (s - t) + C * (T + 1) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hne : {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a}.Nonempty :=
    ⟨_, fun _ => a₀, measurable_const, rfl⟩
  have hbdd : BddAbove {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a} :=
    ⟨C * (s - t) + C * (T + 1), by
      rintro c ⟨a, -, rfl⟩
      exact (abs_le.mp (abs_dppLower_le hdata ht0 hts hsT x β a)).2⟩
  refine ⟨hne, hbdd, ?_, csSup_le hne ?_⟩
  · obtain ⟨c, a, ha, rfl⟩ := hne
    exact (abs_le.mp (abs_dppLower_le hdata ht0 hts hsT x β a)).1.trans
      (le_csSup hbdd ⟨a, ha, rfl⟩)
  · rintro c ⟨a, -, rfl⟩
    exact (abs_le.mp (abs_dppLower_le hdata ht0 hts hsT x β a)).2

/-- First half of the book's proof: `V ≤ W` (gluing a nearly optimal strategy on `[t, s)` with
nearly optimal strategies for the points reached at time `s`). -/
private lemma lowerGameValue_le_dpp (hdata : IsGameData f h g C) {t s T : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) :
    lowerGameValue f h g T t x ≤ sInf (dppLowerSet f h g T t s x) := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hne : (dppLowerSet f h g T t s x).Nonempty :=
    ⟨_, fun _ => fun _ => b₀, isNonAnticipating_const t T b₀, rfl⟩
  obtain ⟨r, ⟨δ, hδ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (sInf (dppLowerSet f h g T t s x)) (half_pos hε))
  obtain ⟨-, hδbdd, -, -⟩ := dppSet_props hdata ht0 hts hsT x δ
  have hz : ∀ z : E n, ∃ δz : (ℝ → A) → (ℝ → B), IsNonAnticipating s T δz ∧
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g s T z a (δz a)} <
        lowerGameValue f h g T s z + ε / 2 := fun z =>
    lowerGameValue_exists_lt z (half_pos hε)
  choose δz hδzNA hδzlt using hz
  have hβ : IsNonAnticipating t T
      (fun a => spliceControl s (δ a) (δz (gameTrajectory f t T x a (δ a) s) a)) := by
    refine isNonAnticipating_splice_dep hts hsT hδ hδzNA ?_
    intro a₁ a₂ ha₁ ha₂ hae
    exact gameTrajectory_congr_ae_of_le hdata hts hsT x ha₁ ha₂ (hδ.1 _ ha₁) (hδ.1 _ ha₂) hae
      (hδ.2 a₁ a₂ ha₁ ha₂ s ⟨hts, hsT⟩ hae) s ⟨hts, le_rfl⟩
  have hkey : ∀ a : ℝ → A, Measurable a →
      gamePayoff f h g t T x a
          (spliceControl s (δ a) (δz (gameTrajectory f t T x a (δ a) s) a)) <
        dppLower f h g T t s x δ a + ε / 2 := by
    intro a ha
    have hδa := hδ.1 a ha
    have hβa : Measurable (spliceControl s (δ a) (δz (gameTrajectory f t T x a (δ a) s) a)) :=
      hβ.1 a ha
    have hae : spliceControl s (δ a) (δz (gameTrajectory f t T x a (δ a) s) a) =ᵐ[
        volume.restrict (Set.Ico t s)] δ a := spliceControl_ae_left _ _
    have hy := gameTrajectory_congr_ae_of_le hdata hts hsT x ha ha hβa hδa EventuallyEq.rfl hae
    have hint := integral_h_congr (h := h) (a₁ := a) (a₂ := a) hts hy EventuallyEq.rfl hae
    rw [gamePayoff_split hdata hts hsT x ha hβa, hy s ⟨hts, le_rfl⟩, hint]
    have hpay := gamePayoff_congr_ae hdata hsT (gameTrajectory f t T x a (δ a) s) ha ha hβa
      ((hδzNA _).1 a ha) EventuallyEq.rfl (spliceControl_ae_right _ _)
    rw [hpay]
    have hle := le_sSup_inner hdata hsT (gameTrajectory f t T x a (δ a) s)
      (hδzNA (gameTrajectory f t T x a (δ a) s)) ha
    have h3 := hδzlt (gameTrajectory f t T x a (δ a) s)
    unfold dppLower
    linarith
  have hsup : sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a
      (spliceControl s (δ a) (δz (gameTrajectory f t T x a (δ a) s) a))} ≤
        sInf (dppLowerSet f h g T t s x) + ε := by
    refine csSup_le (lower_inner_props hdata (hts.trans hsT) x hβ).1 ?_
    rintro c ⟨a, ha, rfl⟩
    have h1 := hkey a ha
    have h2 : dppLower f h g T t s x δ a ≤
        sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x δ a} :=
      le_csSup hδbdd ⟨a, ha, rfl⟩
    linarith
  exact (lowerGameValue_le_sSup hdata (hts.trans hsT) x hβ).trans hsup

/-- Second half of the book's proof: `W ≤ V` (restricting a nearly optimal strategy to
`[s, T]` after fixing a control on `[t, s)`). -/
private lemma dpp_le_lowerGameValue (hdata : IsGameData f h g C) {t s T : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) :
    sInf (dppLowerSet f h g T t s x) ≤ lowerGameValue f h g T t x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨β, hβ, hβlt⟩ := lowerGameValue_exists_lt (f := f) (h := h) (g := g) (t := t) (T := T)
    x hε4
  obtain ⟨hΦne, hΦbdd, hΦlo, hΦhi⟩ := dppSet_props hdata ht0 hts hsT x β
  have hW : sInf (dppLowerSet f h g T t s x) ≤
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a} := by
    refine csInf_le ⟨-(C * (s - t) + C * (T + 1)), ?_⟩ ⟨β, hβ, rfl⟩
    rintro r ⟨β', -, rfl⟩
    exact (dppSet_props hdata ht0 hts hsT x β').2.2.1
  obtain ⟨_, ⟨a₁, ha₁, rfl⟩, hc₁⟩ := exists_lt_of_lt_csSup hΦne (sub_lt_self _ hε4)
  obtain ⟨z, hz⟩ : ∃ z, gameTrajectory f t T x a₁ (β a₁) s = z := ⟨_, rfl⟩
  have hdef : dppLower f h g T t s x β a₁ =
      (∫ τ in t..s, h (gameTrajectory f t T x a₁ (β a₁) τ) (a₁ τ) (β a₁ τ)) +
        lowerGameValue f h g T s z := by
    unfold dppLower; rw [hz]
  rw [hdef] at hc₁
  have hβs := isNonAnticipating_comp_splice hts hsT hβ ha₁
  have hV : lowerGameValue f h g T s z ≤
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
        c = gamePayoff f h g s T z a (β (spliceControl s a₁ a))} :=
    lowerGameValue_le_sSup hdata hsT z hβs
  obtain ⟨hne₂, hbdd₂⟩ : {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
      c = gamePayoff f h g s T z a (β (spliceControl s a₁ a))}.Nonempty ∧
      BddAbove {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
        c = gamePayoff f h g s T z a (β (spliceControl s a₁ a))} :=
    lower_inner_props hdata hsT z hβs
  obtain ⟨_, ⟨a₂, ha₂, rfl⟩, hc₂⟩ := exists_lt_of_lt_csSup hne₂ (sub_lt_self _ hε4)
  have ha : Measurable (spliceControl s a₁ a₂) := measurable_spliceControl ha₁ ha₂
  have hβa := hβ.1 _ ha
  have hβa₁ := hβ.1 a₁ ha₁
  have haea : spliceControl s a₁ a₂ =ᵐ[volume.restrict (Set.Ico t s)] a₁ :=
    spliceControl_ae_left _ _
  have hβae := hβ.2 _ a₁ ha ha₁ s ⟨hts, hsT⟩ haea
  have hy := gameTrajectory_congr_ae_of_le hdata hts hsT x ha ha₁ hβa hβa₁ haea hβae
  have hint := integral_h_congr (h := h) hts hy haea hβae
  have hpay1 := gamePayoff_split hdata hts hsT x ha hβa
  rw [hy s ⟨hts, le_rfl⟩, hz, hint] at hpay1
  have hpay2 : gamePayoff f h g s T z (spliceControl s a₁ a₂) (β (spliceControl s a₁ a₂)) =
      gamePayoff f h g s T z a₂ (β (spliceControl s a₁ a₂)) :=
    gamePayoff_congr_ae hdata hsT z ha ha₂ hβa hβa (spliceControl_ae_right _ _)
      EventuallyEq.rfl
  have hle : gamePayoff f h g t T x (spliceControl s a₁ a₂) (β (spliceControl s a₁ a₂)) ≤
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)} :=
    le_sSup_inner hdata (hts.trans hsT) x hβ (measurable_spliceControl ha₁ ha₂)
  have hc₂' : sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
      c = gamePayoff f h g s T z a (β (spliceControl s a₁ a))} - ε / 4 <
      gamePayoff f h g s T z a₂ (β (spliceControl s a₁ a₂)) := hc₂
  linarith

private lemma lowerGameValue_eq_dpp (hdata : IsGameData f h g C) {t s T : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) :
    lowerGameValue f h g T t x = sInf (dppLowerSet f h g T t s x) :=
  le_antisymm (lowerGameValue_le_dpp hdata ht0 hts hsT x)
    (dpp_le_lowerGameValue hdata ht0 hts hsT x)

end DPP

/-- **Theorem 3.8, dynamic programming principle for the lower value `V`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter3-HJ.tex`, statement lines 252–260,
proof lines 263–351; the book gives no label):
for `0 ≤ t < t + σ ≤ T`,
`V(t, x) = inf_{β ∈ Γ_t} sup_{a ∈ A_t}
  { ∫_t^{t+σ} h(y(s), a(s), β[a](s)) ds + V(t + σ, y(t + σ)) }`,
where `y = gameTrajectory f t T x a (β a)`. The trajectory is taken on `[t, T]`: by uniqueness it
agrees on `[t, t + σ]` with the trajectory on `[t, t + σ]` that the book writes `y_x`. -/
theorem lowerGameValue_dpp {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t σ : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    lowerGameValue f h g T t x =
      sInf {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
        r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
          c = (∫ s in t..t + σ, h (gameTrajectory f t T x a (β a) s) (a s) (β a s)) +
            lowerGameValue f h g T (t + σ) (gameTrajectory f t T x a (β a) (t + σ))}} :=
  lowerGameValue_eq_dpp hdata ht0 (by linarith) htσ x

/-! ### Exchanging the players -/

private lemma neg_minimax {α β : Type*} (P : α → Prop) (Q : β → Prop) (Ψ : α → β → ℝ) :
    sInf {r : ℝ | ∃ a, P a ∧ r = sSup {c : ℝ | ∃ b, Q b ∧ c = -Ψ a b}} =
      -sSup {r : ℝ | ∃ a, P a ∧ r = sInf {c : ℝ | ∃ b, Q b ∧ c = Ψ a b}} := by
  have h1 : ∀ a, sSup {c : ℝ | ∃ b, Q b ∧ c = -Ψ a b} = -sInf {c : ℝ | ∃ b, Q b ∧ c = Ψ a b} := by
    intro a
    rw [Real.sInf_def {c : ℝ | ∃ b, Q b ∧ c = Ψ a b}]
    have : -{c : ℝ | ∃ b, Q b ∧ c = Ψ a b} = {c : ℝ | ∃ b, Q b ∧ c = -Ψ a b} := by
      ext c
      simp only [Set.mem_neg, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b, hb, h⟩; exact ⟨b, hb, by linarith⟩
      · rintro ⟨b, hb, h⟩; exact ⟨b, hb, by linarith⟩
    rw [this, neg_neg]
  simp_rw [h1]
  rw [Real.sInf_def {r : ℝ | ∃ a, P a ∧ r = -sInf {c : ℝ | ∃ b, Q b ∧ c = Ψ a b}}]
  congr 2
  ext r
  simp only [Set.mem_neg, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by linarith⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by linarith⟩

section Swap

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}

/-- Exchanging the players and negating the payoff preserves the standing assumptions. -/
lemma isGameData_swap (hdata : IsGameData f h g C) :
    IsGameData (fun x b a => f x a b) (fun x b a => -h x a b) (fun x => -g x) C where
  C_nonneg := hdata.C_nonneg
  f_cont := hdata.f_cont.comp
    (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst))
  f_bound := fun x b a => hdata.f_bound x a b
  f_lip := fun x₁ x₂ b a => hdata.f_lip x₁ x₂ a b
  h_cont := (hdata.h_cont.comp
    (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst))).neg
  h_bound := fun x b a => by rw [abs_neg]; exact hdata.h_bound x a b
  h_lip := fun x₁ x₂ b a => by
    rw [show -h x₁ a b - -h x₂ a b = -(h x₁ a b - h x₂ a b) by ring, abs_neg]
    exact hdata.h_lip x₁ x₂ a b
  g_bound := fun x => by rw [abs_neg]; exact hdata.g_bound x
  g_lip := fun x₁ x₂ => by
    rw [show -g x₁ - -g x₂ = -(g x₁ - g x₂) by ring, abs_neg]
    exact hdata.g_lip x₁ x₂

/-- Exchanging the players does not change the trajectory. -/
lemma gameTrajectory_swap (t T : ℝ) (x : E n) (a : ℝ → A) (b : ℝ → B) :
    gameTrajectory (fun x b a => f x a b) t T x b a = gameTrajectory f t T x a b := rfl

/-- Exchanging the players and negating the costs negates the payoff. -/
lemma gamePayoff_swap (t T : ℝ) (x : E n) (a : ℝ → A) (b : ℝ → B) :
    gamePayoff (fun x b a => f x a b) (fun x b a => -h x a b) (fun x => -g x) t T x b a =
      -gamePayoff f h g t T x a b := by
  simp only [gamePayoff, gameTrajectory_swap, intervalIntegral.integral_neg]
  ring

/-- The lower value of the game with the players exchanged and the payoff negated is minus the
upper value of the original game. -/
lemma lowerGameValue_swap (T t : ℝ) (x : E n) :
    lowerGameValue (fun x b a => f x a b) (fun x b a => -h x a b) (fun x => -g x) T t x =
      -upperGameValue f h g T t x := by
  unfold lowerGameValue upperGameValue
  simp only [gamePayoff_swap]
  exact neg_minimax (fun α : (ℝ → B) → (ℝ → A) => IsNonAnticipating t T α)
    (fun b : ℝ → B => Measurable b) (fun α b => gamePayoff f h g t T x (α b) b)

end Swap

/-- **Theorem 3.8, dynamic programming principle for the upper value `U`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter3-HJ.tex`, statement lines 252–260;
the book says the proof is similar to the one for `V`):
for `0 ≤ t < t + σ ≤ T`,
`U(t, x) = sup_{α ∈ Σ_t} inf_{b ∈ B_t}
  { ∫_t^{t+σ} h(y(s), α[b](s), b(s)) ds + U(t + σ, y(t + σ)) }`,
where `y = gameTrajectory f t T x (α b) b`. -/
theorem upperGameValue_dpp {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t σ : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    upperGameValue f h g T t x =
      sSup {r : ℝ | ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α ∧
        r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧
          c = (∫ s in t..t + σ, h (gameTrajectory f t T x (α b) b s) (α b s) (b s)) +
            upperGameValue f h g T (t + σ) (gameTrajectory f t T x (α b) b (t + σ))}} := by
  have hd := lowerGameValue_dpp (isGameData_swap hdata) ht0 hσ htσ x
  simp only [lowerGameValue_swap, gameTrajectory_swap, intervalIntegral.integral_neg,
    ← neg_add] at hd
  exact neg_inj.mp (hd.trans (neg_minimax (fun α : (ℝ → B) → (ℝ → A) => IsNonAnticipating t T α)
    (fun b : ℝ → B => Measurable b) (fun α b =>
      (∫ s in t..t + σ, h (gameTrajectory f t T x (α b) b s) (α b s) (b s)) +
        upperGameValue f h g T (t + σ) (gameTrajectory f t T x (α b) b (t + σ)))))

/-! ### Lipschitz continuity in time (Proposition 3.9, Exercise 36) -/

section Time

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}

private lemma norm_gameTrajectory_sub_le (hdata : IsGameData f h g C) {t T : ℝ} (htT : t ≤ T)
    (x : E n) {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b) {τ : ℝ}
    (hτ : τ ∈ Set.Icc t T) :
    ‖gameTrajectory f t T x a b τ - x‖ ≤ C * (τ - t) := by
  have hy := (gameTrajectory_exists_unique hdata htT x ha hb).1
  have h1 := hy.2.2 τ hτ
  have h2 : gameTrajectory f t T x a b τ - x =
      ∫ s in t..τ, f (gameTrajectory f t T x a b s) (a s) (b s) := by
    rw [h1]; abel
  rw [h2]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := τ) (C := C)
    (f := fun s => f (gameTrajectory f t T x a b s) (a s) (b s)) fun s _ => hdata.f_bound _ _ _
  rwa [abs_of_nonneg (sub_nonneg.mpr hτ.1)] at h3

private lemma abs_dppLower_sub_le (hdata : IsGameData f h g C) {t s T : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) {β : (ℝ → A) → (ℝ → B)}
    (hβ : IsNonAnticipating t T β) {a : ℝ → A} (ha : Measurable a) :
    |dppLower f h g T t s x β a - lowerGameValue f h g T s x| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * (s - t) := by
  unfold dppLower
  have hI := abs_integral_h_le (h := h) hdata hts (gameTrajectory f t T x a (β a)) a (β a)
  have hV := lowerGameValue_lipschitz_space hdata (ht0.trans hts) hsT
    (gameTrajectory f t T x a (β a) s) x
  have hd := norm_gameTrajectory_sub_le hdata (hts.trans hsT) x ha (hβ.1 a ha) ⟨hts, hsT⟩
  have hL : 0 ≤ C * (T + 1) * Real.exp (C * T) := by
    have : 0 ≤ T + 1 := by linarith [hts, hsT, ht0]
    exact mul_nonneg (mul_nonneg hdata.C_nonneg this) (Real.exp_pos _).le
  have h4 : C * (T + 1) * Real.exp (C * T) * ‖gameTrajectory f t T x a (β a) s - x‖ ≤
      C * (T + 1) * Real.exp (C * T) * (C * (s - t)) := mul_le_mul_of_nonneg_left hd hL
  calc |(∫ τ in t..s, h (gameTrajectory f t T x a (β a) τ) (a τ) (β a τ)) +
        lowerGameValue f h g T s (gameTrajectory f t T x a (β a) s) -
        lowerGameValue f h g T s x|
      = |(∫ τ in t..s, h (gameTrajectory f t T x a (β a) τ) (a τ) (β a τ)) +
        (lowerGameValue f h g T s (gameTrajectory f t T x a (β a) s) -
          lowerGameValue f h g T s x)| := by ring_nf
    _ ≤ C * (s - t) + C * (T + 1) * Real.exp (C * T) * (C * (s - t)) :=
        (abs_add_le _ _).trans (add_le_add hI (hV.trans h4))
    _ = C * (1 + C * (T + 1) * Real.exp (C * T)) * (s - t) := by ring

private lemma lowerGameValue_time_le (hdata : IsGameData f h g C) {t s T : ℝ} (ht0 : 0 ≤ t)
    (hts : t ≤ s) (hsT : s ≤ T) (x : E n) :
    |lowerGameValue f h g T t x - lowerGameValue f h g T s x| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * (s - t) := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  rw [lowerGameValue_eq_dpp hdata ht0 hts hsT x]
  have hset : ∀ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β →
      |sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a} -
        lowerGameValue f h g T s x| ≤ C * (1 + C * (T + 1) * Real.exp (C * T)) * (s - t) := by
    intro β hβ
    obtain ⟨hne, hbdd, -, -⟩ := dppSet_props hdata ht0 hts hsT x β
    have hb := fun a (ha : Measurable a) => abs_dppLower_sub_le hdata ht0 hts hsT x hβ ha
    rw [abs_le]
    constructor
    · obtain ⟨c, a, ha, rfl⟩ := hne
      have h1 := (abs_le.mp (hb a ha)).1
      have h2 := le_csSup hbdd ⟨a, ha, rfl⟩
      linarith
    · have : sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = dppLower f h g T t s x β a} ≤
          lowerGameValue f h g T s x + C * (1 + C * (T + 1) * Real.exp (C * T)) * (s - t) :=
        csSup_le hne (by
          rintro c ⟨a, ha, rfl⟩
          linarith [(abs_le.mp (hb a ha)).2])
      linarith
  have hne2 : (dppLowerSet f h g T t s x).Nonempty :=
    ⟨_, fun _ => fun _ => b₀, isNonAnticipating_const t T b₀, rfl⟩
  have hlow : lowerGameValue f h g T s x -
      C * (1 + C * (T + 1) * Real.exp (C * T)) * (s - t) ≤ sInf (dppLowerSet f h g T t s x) :=
    le_csInf hne2 (by
      rintro r ⟨β, hβ, rfl⟩
      linarith [(abs_le.mp (hset β hβ)).1])
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  obtain ⟨r, β, hβ, rfl⟩ := hne2
  have hbb : BddBelow (dppLowerSet f h g T t s x) :=
    ⟨lowerGameValue f h g T s x - C * (1 + C * (T + 1) * Real.exp (C * T)) * (s - t), by
      rintro r ⟨β', hβ', rfl⟩
      linarith [(abs_le.mp (hset β' hβ')).1]⟩
  have := csInf_le hbb ⟨β, hβ, rfl⟩
  linarith [(abs_le.mp (hset β hβ)).2]

end Time

/-- **Proposition 3.9, Lipschitz continuity of `V` in time** (Exercise 36; Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, label `prop:bound upper lower values`,
statement `chapter3-HJ.tex`, lines 357–374, exercise lines 514–516):
for `t₁, t₂ ∈ [0, T]`,
`|V(t₁, x) - V(t₂, x)| ≤ C (1 + C (T + 1) exp(C T)) |t₁ - t₂|`. -/
theorem lowerGameValue_lipschitz_time {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (x : EuclideanSpace ℝ (Fin n)) :
    |lowerGameValue f h g T t₁ x - lowerGameValue f h g T t₂ x| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * |t₁ - t₂| := by
  rcases le_total t₁ t₂ with h12 | h21
  · have := lowerGameValue_time_le hdata ht₁ h12 ht₂T x
    rwa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]
  · have := lowerGameValue_time_le hdata ht₂ h21 ht₁T x
    rwa [abs_sub_comm (lowerGameValue f h g T t₁ x), abs_of_nonneg (sub_nonneg.mpr h21)]

/-- **Proposition 3.9, Lipschitz continuity of `U` in time** (Exercise 36; Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, label `prop:bound upper lower values`,
`chapter3-HJ.tex`, lines 357–374 and 514–516):
for `t₁, t₂ ∈ [0, T]`,
`|U(t₁, x) - U(t₂, x)| ≤ C (1 + C (T + 1) exp(C T)) |t₁ - t₂|`. -/
theorem upperGameValue_lipschitz_time {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (x : EuclideanSpace ℝ (Fin n)) :
    |upperGameValue f h g T t₁ x - upperGameValue f h g T t₂ x| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * |t₁ - t₂| := by
  have e : ∀ t' : ℝ, upperGameValue f h g T t' x = -lowerGameValue (fun x b a => f x a b)
      (fun x b a => -h x a b) (fun x => -g x) T t' x := fun t' => by
    rw [lowerGameValue_swap, neg_neg]
  rw [e t₁, e t₂, show -lowerGameValue (fun x b a => f x a b)
      (fun x b a => -h x a b) (fun x => -g x) T t₁ x -
      -lowerGameValue (fun x b a => f x a b)
      (fun x b a => -h x a b) (fun x => -g x) T t₂ x =
      -(lowerGameValue (fun x b a => f x a b)
      (fun x b a => -h x a b) (fun x => -g x) T t₁ x -
      lowerGameValue (fun x b a => f x a b)
      (fun x b a => -h x a b) (fun x => -g x) T t₂ x) by ring, abs_neg]
  exact lowerGameValue_lipschitz_time (isGameData_swap hdata) ht₁ ht₁T ht₂ ht₂T x

/-- **Proposition 3.9, joint Lipschitz bound for `V`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 357–428):
for `t₁, t₂ ∈ [0, T]` and `x₁, x₂ ∈ ℝⁿ`, with `L = C (T + 1) exp(C T)`,
`|V(t₁, x₁) - V(t₂, x₂)| ≤ C (1 + L) |t₁ - t₂| + L ‖x₁ - x₂‖`. Together with
`abs_lowerGameValue_le`, `V` is bounded and Lipschitz on `[0, T] × ℝⁿ`. -/
theorem lowerGameValue_lipschitz {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |lowerGameValue f h g T t₁ x₁ - lowerGameValue f h g T t₂ x₂| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * |t₁ - t₂| +
        C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ :=
  calc |lowerGameValue f h g T t₁ x₁ - lowerGameValue f h g T t₂ x₂|
      = |(lowerGameValue f h g T t₁ x₁ - lowerGameValue f h g T t₂ x₁) +
          (lowerGameValue f h g T t₂ x₁ - lowerGameValue f h g T t₂ x₂)| := by ring_nf
    _ ≤ |lowerGameValue f h g T t₁ x₁ - lowerGameValue f h g T t₂ x₁| +
          |lowerGameValue f h g T t₂ x₁ - lowerGameValue f h g T t₂ x₂| := abs_add_le _ _
    _ ≤ _ := add_le_add (lowerGameValue_lipschitz_time hdata ht₁ ht₁T ht₂ ht₂T x₁)
          (lowerGameValue_lipschitz_space hdata ht₂ ht₂T x₁ x₂)

/-- **Proposition 3.9, joint Lipschitz bound for `U`**
(`chapter3-HJ.tex`, lines 357–428): same bound as for `V`. -/
theorem upperGameValue_lipschitz {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂ : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |upperGameValue f h g T t₁ x₁ - upperGameValue f h g T t₂ x₂| ≤
      C * (1 + C * (T + 1) * Real.exp (C * T)) * |t₁ - t₂| +
        C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ :=
  calc |upperGameValue f h g T t₁ x₁ - upperGameValue f h g T t₂ x₂|
      = |(upperGameValue f h g T t₁ x₁ - upperGameValue f h g T t₂ x₁) +
          (upperGameValue f h g T t₂ x₁ - upperGameValue f h g T t₂ x₂)| := by ring_nf
    _ ≤ |upperGameValue f h g T t₁ x₁ - upperGameValue f h g T t₂ x₁| +
          |upperGameValue f h g T t₂ x₁ - upperGameValue f h g T t₂ x₂| := abs_add_le _ _
    _ ≤ _ := add_le_add (upperGameValue_lipschitz_time hdata ht₁ ht₁T ht₂ ht₂T x₁)
          (upperGameValue_lipschitz_space hdata ht₂ ht₂T x₁ x₂)

end PDEBase.Control
