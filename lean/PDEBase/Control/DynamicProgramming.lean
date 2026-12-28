/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.ActionValueBasics
import PDEBase.Control.TonelliExistence

/-!
# Dynamic programming and regularity of the value function of a Tonelli problem

Concatenation and restriction of admissible velocities, the dynamic programming principle
(Evans, *Partial Differential Equations*, Section 10.3.2, Theorem 1, p. 592; Fleming–Soner,
Chapter I, Section I.3), and the Lipschitz (Evans, Section 10.3.3, Lemma, p. 594) and
semiconcavity estimates of the value function in space.

## Main declarations

* `PDEBase.Control.concat`, `PDEBase.Control.admissible_concat`,
  `PDEBase.Control.action_split`, `PDEBase.Control.action_concat`.
* `PDEBase.Control.value_dpp`: `value t x = ⨅ ω, (∫_t^s (L - c)(γ, ω) + value s (γ s))`.
* `PDEBase.Control.tail_optimal`: the tail of an optimal velocity is optimal.
* `PDEBase.Control.value_le_value_add`: the one-sided time estimate.
* `PDEBase.Control.value_lipschitz_x`: Lipschitz continuity in space.
* `PDEBase.Control.value_semiconcave`: semiconcavity in space.

## Implementation notes

All estimates are proved with `ε`-optimal velocities, so the existence of minimizers
(`PDEBase.Control.exists_minimizer`) is not used here.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-! ### Concatenation and restriction -/

section Concat

variable {r t s T : ℝ} {ω ω₁ ω₂ : ℝ → Euc d}

/-- The velocity `ω₁` up to time `s` followed by `ω₂`. -/
def concat (s : ℝ) (ω₁ ω₂ : ℝ → Euc d) : ℝ → Euc d := fun σ => if σ ≤ s then ω₁ σ else ω₂ σ

/-- An admissible velocity from `t` is admissible from every later time `s`. -/
lemma admissible_restrict (hts : t ≤ s) (h : Admissible r T t ω) : Admissible r T s ω :=
  MemLp.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hts) le_rfl) h

/-- Concatenation of admissible velocities is admissible. -/
theorem admissible_concat (hts : t ≤ s) (h₁ : Admissible r T t ω₁) (h₂ : Admissible r T s ω₂) :
    Admissible r T t (concat s ω₁ ω₂) := by
  have e : concat s ω₁ ω₂ = (Iic s).indicator ω₁ + (Ioi s).indicator ω₂ := by
    funext σ
    by_cases hσ : σ ≤ s
    · have h1 : σ ∈ Iic s := hσ
      have h2 : σ ∉ Ioi s := not_lt.2 hσ
      rw [Pi.add_apply, indicator_of_mem h1, indicator_of_notMem h2]
      simp [concat, hσ]
    · have h1 : σ ∉ Iic s := hσ
      have h2 : σ ∈ Ioi s := lt_of_not_ge hσ
      rw [Pi.add_apply, indicator_of_notMem h1, indicator_of_mem h2]
      simp [concat, hσ]
  rw [e]
  refine MemLp.add (MemLp.indicator measurableSet_Iic.nullMeasurableSet h₁) ?_
  refine (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 ?_
  refine MemLp.mono_measure ?_ h₂
  rw [Measure.restrict_restrict measurableSet_Ioi]
  refine Measure.restrict_mono ?_ le_rfl
  intro σ hσ
  exact ⟨hσ.1, hσ.2.2⟩

lemma intervalIntegrable_sub {f : ℝ → Euc d} {a b : ℝ} (hi : IntervalIntegrable f volume t T)
    (ht : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T) : IntervalIntegrable f volume a b :=
  hi.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ht.trans (hab.trans hbT))]
    exact Icc_subset_Icc ht hbT)

lemma intervalIntegrable_sub_real {f : ℝ → ℝ} {a b : ℝ} (hi : IntervalIntegrable f volume t T)
    (ht : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T) : IntervalIntegrable f volume a b :=
  hi.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ht.trans (hab.trans hbT))]
    exact Icc_subset_Icc ht hbT)

/-- The path restarted at time `s` is the original path. -/
lemma path_path {x : Euc d} {σ : ℝ} (hr : 1 < r) (hts : t ≤ s) (hsσ : s ≤ σ) (hσT : σ ≤ T)
    (h : Admissible r T t ω) : path (path x t ω s) s ω σ = path x t ω σ := by
  unfold path
  have hi := admissible_intervalIntegrable hr (hts.trans (hsσ.trans hσT)) h
  rw [add_assoc, integral_add_adjacent_intervals
    (intervalIntegrable_sub hi le_rfl hts (hsσ.trans hσT))
    (intervalIntegrable_sub hi hts hsσ hσT)]

lemma path_add (x k : Euc d) (t : ℝ) (ω : ℝ → Euc d) (σ : ℝ) :
    path (x + k) t ω σ = path x t ω σ + k := by
  unfold path; abel

lemma path_sub (x k : Euc d) (t : ℝ) (ω : ℝ → Euc d) (σ : ℝ) :
    path (x - k) t ω σ = path x t ω σ - k := by
  unfold path; abel

variable {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ} {a b B A M Ac : ℝ}
  {K : NNReal}

/-- The action splits at an intermediate time: the cost on `[t, s]` plus the action of the
restricted velocity from the point reached at time `s`. -/
theorem action_split (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hts : t ≤ s)
    (hsT : s ≤ T) (h : Admissible r T t ω) (x : Euc d) :
    action L c g T t x ω =
      (∫ σ in t..s, (L (path x t ω σ) (ω σ) - c (path x t ω σ) σ)) +
        action L c g T s (path x t ω s) ω := by
  have hI := intervalIntegrable_running_path hL hc (hts.trans hsT) h x
  have e1 : path (path x t ω s) s ω T = path x t ω T := path_path hL.one_lt hts hsT le_rfl h
  have e2 : ∫ σ in s..T, (L (path (path x t ω s) s ω σ) (ω σ) -
      c (path (path x t ω s) s ω σ) σ) =
      ∫ σ in s..T, (L (path x t ω σ) (ω σ) - c (path x t ω σ) σ) := by
    rw [integral_of_le hsT, integral_of_le hsT]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    beta_reduce
    rw [path_path hL.one_lt hts hσ.1.le hσ.2 h]
  unfold action
  rw [e1, e2, ← integral_add_adjacent_intervals
    (intervalIntegrable_sub_real hI le_rfl hts hsT) (intervalIntegrable_sub_real hI hts hsT le_rfl)]
  ring

/-- The action of a concatenation. -/
theorem action_concat (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hts : t ≤ s)
    (hsT : s ≤ T) (h₁ : Admissible r T t ω₁) (h₂ : Admissible r T s ω₂) (x : Euc d) :
    action L c g T t x (concat s ω₁ ω₂) =
      (∫ σ in t..s, (L (path x t ω₁ σ) (ω₁ σ) - c (path x t ω₁ σ) σ)) +
        action L c g T s (path x t ω₁ s) ω₂ := by
  have hcat := admissible_concat hts h₁ h₂
  rw [action_split hL hc hts hsT hcat x]
  have hA1 : concat s ω₁ ω₂ =ᵐ[volume.restrict (Ioc t s)] ω₁ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ => by simp [concat, hσ.2]
  have hA2 : concat s ω₁ ω₂ =ᵐ[volume.restrict (Ioc s T)] ω₂ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ => by simp [concat, not_le.2 hσ.1]
  have hp : ∀ σ ∈ Icc t s, path x t (concat s ω₁ ω₂) σ = path x t ω₁ σ := fun σ hσ =>
    path_congr hA1 hσ
  have hI : ∫ σ in t..s, (L (path x t (concat s ω₁ ω₂) σ) (concat s ω₁ ω₂ σ) -
      c (path x t (concat s ω₁ ω₂) σ) σ) =
      ∫ σ in t..s, (L (path x t ω₁ σ) (ω₁ σ) - c (path x t ω₁ σ) σ) := by
    rw [integral_of_le hts, integral_of_le hts]
    refine integral_congr_ae ?_
    filter_upwards [hA1, ae_restrict_mem measurableSet_Ioc] with σ hσ hm
    rw [hp σ ⟨hm.1.le, hm.2⟩, hσ]
  rw [hI, hp s ⟨hts, le_rfl⟩]
  congr 1
  exact action_congr hsT hA2

end Concat

/-! ### The dynamic programming principle -/

section DPP

variable {r t s T : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal}

/-- For every `ε > 0` there is an `ε`-optimal admissible velocity. -/
lemma exists_lt_value {ε : ℝ} (hε : 0 < ε) (x : Euc d) :
    ∃ ω : ℝ → Euc d, Admissible r T t ω ∧
      action L c g T t x ω < value r L c g T t x + ε := by
  haveI : Nonempty {ω : ℝ → Euc d // Admissible r T t ω} := nonempty_admissible
  have h1 : (⨅ ω : {ω : ℝ → Euc d // Admissible r T t ω}, action L c g T t x ω.1) <
      value r L c g T t x + ε := lt_add_of_pos_right _ hε
  obtain ⟨ω, hω⟩ := exists_lt_of_ciInf_lt h1
  exact ⟨ω.1, ω.2, hω⟩

/-- `value ≤` the cost on `[t, s]` plus the value at the point reached. -/
theorem value_le_run_add_value (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (hts : t ≤ s) (hsT : s ≤ T) (h : Admissible r T t ω)
    (x : Euc d) :
    value r L c g T t x ≤
      (∫ σ in t..s, (L (path x t ω σ) (ω σ) - c (path x t ω σ) σ)) +
        value r L c g T s (path x t ω s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ω₂, h₂, hlt⟩ := exists_lt_value (t := s) (L := L) (c := c) (g := g) hε (path x t ω s)
  have := value_le_action hL hc hg (hts.trans hsT) (admissible_concat hts h h₂) x
  rw [action_concat hL hc hts hsT h h₂] at this
  linarith

/-- **Dynamic programming principle.** -/
theorem value_dpp (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hg : LipschitzWith K g)
    (hts : t ≤ s) (hsT : s ≤ T) (x : Euc d) :
    value r L c g T t x = ⨅ ω : {ω : ℝ → Euc d // Admissible r T t ω},
      ((∫ σ in t..s, (L (path x t ω.1 σ) (ω.1 σ) - c (path x t ω.1 σ) σ)) +
        value r L c g T s (path x t ω.1 s)) := by
  haveI : Nonempty {ω : ℝ → Euc d // Admissible r T t ω} := nonempty_admissible
  refine le_antisymm (le_ciInf fun ω => value_le_run_add_value hL hc hg hts hsT ω.2 x) ?_
  show _ ≤ ⨅ ω : {ω : ℝ → Euc d // Admissible r T t ω}, action L c g T t x ω.1
  refine ciInf_mono ⟨value r L c g T t x, ?_⟩ fun ω => ?_
  · rintro _ ⟨ω, rfl⟩
    exact value_le_run_add_value hL hc hg hts hsT ω.2 x
  rw [action_split hL hc hts hsT ω.2 x]
  have := value_le_action hL hc hg hsT (admissible_restrict hts ω.2) (path x t ω.1 s)
  linarith

/-- **The tail of an optimal velocity is optimal.** -/
theorem tail_optimal (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hg : LipschitzWith K g)
    (hts : t ≤ s) (hsT : s ≤ T) (h : Admissible r T t ω) (x : Euc d)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T t ω' →
      action L c g T t x ω ≤ action L c g T t x ω') :
    action L c g T s (path x t ω s) ω = value r L c g T s (path x t ω s) := by
  have h1 : action L c g T t x ω ≤ value r L c g T t x := by
    haveI : Nonempty {ω : ℝ → Euc d // Admissible r T t ω} := nonempty_admissible
    exact le_ciInf fun ω' => hopt ω'.1 ω'.2
  have h2 := value_le_run_add_value hL hc hg hts hsT h x
  have h3 := action_split (g := g) hL hc hts hsT h x
  have h4 := value_le_action hL hc hg hsT (admissible_restrict hts h) (path x t ω s)
  linarith

/-- The one-sided time estimate `value t x ≤ (B + M) (s - t) + value s x`. -/
theorem value_le_value_add (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (hts : t ≤ s) (hsT : s ≤ T) (x : Euc d) :
    value r L c g T t x ≤ (B + M) * (s - t) + value r L c g T s x := by
  have h := value_le_run_add_value hL hc hg hts hsT (admissible_zero (r := r) (T := T) (t := t)) x
  have hp : ∀ σ, path x t (0 : ℝ → Euc d) σ = x := fun σ => by simp [path]
  simp only [hp] at h
  have hI := intervalIntegrable_running_path hL hc (hts.trans hsT)
    (admissible_zero (r := r) (T := T) (t := t)) x
  simp only [hp] at hI
  have hI' := intervalIntegrable_sub_real hI le_rfl hts hsT
  have hle : ∫ σ in t..s, (L x ((0 : ℝ → Euc d) σ) - c x σ) ≤ ∫ _ in t..s, (B + M) := by
    refine intervalIntegral.integral_mono_on hts hI' intervalIntegrable_const fun σ _ => ?_
    have h1 := hL.upper x 0
    have h2 := (abs_le.1 (hc.bound x σ)).1
    have hr0 : (0 : ℝ) < r := by linarith [hL.one_lt]
    simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hr0.ne', add_zero, mul_one] at h1 ⊢
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

end DPP

/-! ### Lipschitz continuity and semiconcavity in space -/

section Space

variable {r t T : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal}

/-- Moving the initial point by `k` changes the action of a fixed velocity by at most
`((T - t) (A + Ac) + K) ‖k‖`. -/
lemma action_shift_le (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hg : LipschitzWith K g)
    (htT : t ≤ T) (h : Admissible r T t ω) (x k : Euc d) :
    action L c g T t (x + k) ω ≤
      action L c g T t x ω + ((T - t) * (A + Ac) + K) * ‖k‖ := by
  have hI₁ := intervalIntegrable_running_path hL hc htT h (x + k)
  have hI₀ := intervalIntegrable_running_path hL hc htT h x
  simp only [path_add] at hI₁
  have hle : ∫ σ in t..T, (L (path x t ω σ + k) (ω σ) - c (path x t ω σ + k) σ) ≤
      ∫ σ in t..T, ((L (path x t ω σ) (ω σ) - c (path x t ω σ) σ) + (A + Ac) * ‖k‖) := by
    refine intervalIntegral.integral_mono_on htT hI₁ (hI₀.add intervalIntegrable_const)
      fun σ _ => ?_
    have h1 := (abs_le.1 (hL.lipschitz (path x t ω σ + k) (path x t ω σ) (ω σ))).2
    have h2 := (abs_le.1 (hc.lipschitz (path x t ω σ + k) (path x t ω σ) σ)).1
    simp only [add_sub_cancel_left] at h1 h2
    linarith
  rw [intervalIntegral.integral_add hI₀ intervalIntegrable_const] at hle
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hgk : g (path x t ω T + k) ≤ g (path x t ω T) + K * ‖k‖ := by
    have := hg.dist_le_mul (path x t ω T + k) (path x t ω T)
    rw [Real.dist_eq, dist_eq_norm] at this
    simp only [add_sub_cancel_left] at this
    linarith [(abs_le.1 this).2]
  unfold action
  simp only [path_add]
  nlinarith [hle, hgk]

/-- The value at `x + k` is at most the value at `x` plus `((T - t) (A + Ac) + K) ‖k‖`. -/
theorem value_le_value_shift (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (x k : Euc d) :
    value r L c g T t (x + k) ≤
      value r L c g T t x + ((T - t) * (A + Ac) + K) * ‖k‖ := by
  rw [← sub_le_iff_le_add]
  refine le_value fun ω hω => ?_
  have h1 := action_shift_le hL hc hg htT hω x k
  have h2 := value_le_action hL hc hg htT hω (x + k)
  linarith

/-- **Lipschitz continuity of the value function in space.** -/
theorem value_lipschitz_x (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (x h : Euc d) :
    |value r L c g T t (x + h) - value r L c g T t x| ≤
      ((T - t) * (A + Ac) + K) * ‖h‖ := by
  have h1 := value_le_value_shift hL hc hg htT x h
  have h2 := value_le_value_shift hL hc hg htT (x + h) (-h)
  simp only [add_neg_cancel_right, norm_neg] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The second difference of the action along a fixed velocity. -/
lemma action_second_diff (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) {BL Bc Cg : ℝ}
    (hBL : ∀ y k v, L (y + k) v - 2 * L y v + L (y - k) v ≤ BL * ‖k‖ ^ 2)
    (hBc : ∀ y k s, -(c (y + k) s - 2 * c y s + c (y - k) s) ≤ Bc * ‖k‖ ^ 2)
    (hCg : ∀ y k, g (y + k) - 2 * g y + g (y - k) ≤ Cg * ‖k‖ ^ 2)
    (htT : t ≤ T) (h : Admissible r T t ω) (x k : Euc d) :
    action L c g T t (x + k) ω - 2 * action L c g T t x ω + action L c g T t (x - k) ω ≤
      ((T - t) * (BL + Bc) + Cg) * ‖k‖ ^ 2 := by
  have hI₁ := intervalIntegrable_running_path hL hc htT h (x + k)
  have hI₀ := intervalIntegrable_running_path hL hc htT h x
  have hI₂ := intervalIntegrable_running_path hL hc htT h (x - k)
  simp only [path_add] at hI₁
  simp only [path_sub] at hI₂
  have hle : ∫ σ in t..T, ((L (path x t ω σ + k) (ω σ) - c (path x t ω σ + k) σ) +
      (L (path x t ω σ - k) (ω σ) - c (path x t ω σ - k) σ) -
        2 * (L (path x t ω σ) (ω σ) - c (path x t ω σ) σ)) ≤
      ∫ _ in t..T, ((BL + Bc) * ‖k‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on htT ((hI₁.add hI₂).sub (hI₀.const_mul 2))
      intervalIntegrable_const fun σ _ => ?_
    have h1 := hBL (path x t ω σ) k (ω σ)
    have h2 := hBc (path x t ω σ) k σ
    linarith
  rw [intervalIntegral.integral_sub (hI₁.add hI₂) (hI₀.const_mul 2),
    intervalIntegral.integral_add hI₁ hI₂, intervalIntegral.integral_const_mul] at hle
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hg2 := hCg (path x t ω T) k
  unfold action
  simp only [path_add, path_sub]
  nlinarith [hle, hg2]

/-- **Semiconcavity of the value function in space.** -/
theorem value_semiconcave (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) {BL Bc Cg : ℝ}
    (hBL : ∀ y k v, L (y + k) v - 2 * L y v + L (y - k) v ≤ BL * ‖k‖ ^ 2)
    (hBc : ∀ y k s, -(c (y + k) s - 2 * c y s + c (y - k) s) ≤ Bc * ‖k‖ ^ 2)
    (hCg : ∀ y k, g (y + k) - 2 * g y + g (y - k) ≤ Cg * ‖k‖ ^ 2)
    (htT : t ≤ T) (x k : Euc d) :
    value r L c g T t (x + k) - 2 * value r L c g T t x + value r L c g T t (x - k) ≤
      ((T - t) * (BL + Bc) + Cg) * ‖k‖ ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ω, hω, hlt⟩ := exists_lt_value (t := t) (T := T) (L := L) (c := c) (g := g)
    (half_pos hε) x
  have h1 := value_le_action hL hc hg htT hω (x + k)
  have h2 := value_le_action hL hc hg htT hω (x - k)
  have h3 := action_second_diff hL hc hBL hBc hCg htT hω x k
  linarith

end Space

/-! ### Lipschitz continuity in time under a speed bound -/

section Time

variable {r t s T : ℝ} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal}

/-- **Lipschitz continuity of the value function in time**, assuming a speed bound `Mv` for
optimal velocities from every initial condition. The constant is
`max (B + M) ((K + T (A + Ac)) Mv + b + M)`. -/
theorem value_time_lipschitz (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (hAc : 0 ≤ Ac) (ht0 : 0 ≤ t) (hts : t ≤ s) (hsT : s ≤ T)
    {Mv : ℝ} (hMv : 0 ≤ Mv)
    (hspeed : ∀ (t' : ℝ) (x' : Euc d) (ω : ℝ → Euc d), 0 ≤ t' → t' ≤ T → Admissible r T t' ω →
      (∀ ω' : ℝ → Euc d, Admissible r T t' ω' →
        action L c g T t' x' ω ≤ action L c g T t' x' ω') →
      ∀ᵐ σ ∂(volume.restrict (Ioc t' T)), ‖ω σ‖ ≤ Mv)
    (x : Euc d) :
    |value r L c g T t x - value r L c g T s x| ≤
      max (B + M) ((K + T * (A + Ac)) * Mv + b + M) * (s - t) := by
  have hst : 0 ≤ s - t := by linarith
  have hup := value_le_value_add hL hc hg hts hsT x
  obtain ⟨ω, hω, hmin⟩ := exists_minimizer hL hc hg (hts.trans hsT) x
  have hspd := hspeed t x ω ht0 (hts.trans hsT) hω hmin
  have hvalue : value r L c g T t x = action L c g T t x ω := by
    haveI : Nonempty {ω : ℝ → Euc d // Admissible r T t ω} := nonempty_admissible
    exact le_antisymm (value_le_action hL hc hg (hts.trans hsT) hω x)
      (le_ciInf fun ω' => hmin ω'.1 ω'.2)
  have htail := tail_optimal hL hc hg hts hsT hω x hmin
  have hsplit := action_split (g := g) hL hc hts hsT hω x
  -- the running cost is bounded below
  have hI := intervalIntegrable_running_path hL hc (hts.trans hsT) hω x
  have hI' := intervalIntegrable_sub_real hI le_rfl hts hsT
  have hlow : ∫ _ in t..s, (-(b + M)) ≤
      ∫ σ in t..s, (L (path x t ω σ) (ω σ) - c (path x t ω σ) σ) := by
    refine intervalIntegral.integral_mono_on hts intervalIntegrable_const hI' fun σ _ => ?_
    have h1 := hL.lower (path x t ω σ) (ω σ)
    have h2 := (abs_le.1 (hc.bound (path x t ω σ) σ)).2
    have : 0 ≤ a * ‖ω σ‖ ^ r := by have := hL.a_pos; positivity
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow
  -- the displacement
  have hdisp : ‖path x t ω s - x‖ ≤ Mv * (s - t) := by
    have : path x t ω s - x = ∫ σ in t..s, ω σ := by simp [path]
    rw [this]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := ω) (g := fun _ => Mv) hts
      (by
        have := (ae_restrict_iff' measurableSet_Ioc).1 hspd
        filter_upwards [this] with σ hσ hmem
        exact hσ ⟨hmem.1, hmem.2.trans hsT⟩) intervalIntegrable_const
    simpa [mul_comm] using h1
  have hlip := value_lipschitz_x hL hc hg hsT (path x t ω s) (x - path x t ω s)
  rw [add_sub_cancel, norm_sub_rev] at hlip
  have hC : 0 ≤ (T - s) * (A + Ac) + K := by
    have := hL.A_nonneg
    have : 0 ≤ T - s := by linarith
    positivity
  have h2 : ((T - s) * (A + Ac) + K) * ‖path x t ω s - x‖ ≤
      (K + T * (A + Ac)) * Mv * (s - t) := by
    calc ((T - s) * (A + Ac) + K) * ‖path x t ω s - x‖
        ≤ ((T - s) * (A + Ac) + K) * (Mv * (s - t)) := mul_le_mul_of_nonneg_left hdisp hC
      _ ≤ (K + T * (A + Ac)) * Mv * (s - t) := by
        have h3 : (T - s) * (A + Ac) ≤ T * (A + Ac) := by
          have := hL.A_nonneg
          nlinarith
        have h4 : 0 ≤ Mv * (s - t) := mul_nonneg hMv hst
        nlinarith
  have hl := (abs_le.1 hlip).2
  have hmax1 : (B + M) * (s - t) ≤ max (B + M) ((K + T * (A + Ac)) * Mv + b + M) * (s - t) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hst
  have hmax2 : ((K + T * (A + Ac)) * Mv + b + M) * (s - t) ≤
      max (B + M) ((K + T * (A + Ac)) * Mv + b + M) * (s - t) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hst
  rw [abs_le]
  constructor
  · nlinarith [hvalue, htail, hsplit, hlow, hl, h2, hmax2]
  · linarith

end Time

end PDEBase.Control

end
