/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Ekeland's Variational Principle and Its Consequences

This module establishes Ekeland's variational principle on complete metric spaces and its classic
consequences: Caristi's fixed point theorem and the existence of minimizing sequences with
asymptotically vanishing Gâteaux derivatives on Banach spaces (Ekeland, 1974; Ekeland and Temam,
1999, Chapter I, Section 6).

## Main results

* `AnalysisBase.Convex.ekeland_variational_principle_real`: Ekeland's variational principle for
  real-valued lower semicontinuous functions bounded below on a complete metric space.
* `AnalysisBase.Convex.ekeland_variational_principle`: Ekeland's variational principle for proper
  `EReal`-valued lower semicontinuous functions bounded below on a complete metric space
  (note `Ekeland-Variational-Principle`).
* `AnalysisBase.Convex.caristi_fixed_point`: Caristi's fixed point theorem on a complete nonempty
  metric space (note `Caristi-Fixed-Point`).
* `AnalysisBase.Convex.almost_critical_minimizing_sequence`: a Gâteaux-differentiable lower
  semicontinuous function bounded below on a Banach space admits a minimizing sequence whose
  derivatives tend to zero in dual norm (note `Almost-Critical-Minimizing-Sequence`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Topology

namespace AnalysisBase.Convex

section RealEkeland

variable {X : Type*} [MetricSpace X]

/-- The Ekeland sublevel cone at `x` with slope `ε`. -/
private def ekelandCone (φ : X → ℝ) (ε : ℝ) (x : X) : Set X :=
  {z : X | φ z + ε * dist x z ≤ φ x}

private lemma mem_ekelandCone_self (φ : X → ℝ) (ε : ℝ) (x : X) :
    x ∈ ekelandCone φ ε x := by
  simp [ekelandCone]

private lemma ekelandCone_trans {φ : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {x y z : X}
    (hy : y ∈ ekelandCone φ ε x) (hz : z ∈ ekelandCone φ ε y) :
    z ∈ ekelandCone φ ε x := by
  change φ y + ε * dist x y ≤ φ x at hy
  change φ z + ε * dist y z ≤ φ y at hz
  change φ z + ε * dist x z ≤ φ x
  have htri : ε * dist x z ≤ ε * dist x y + ε * dist y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hε
  linarith

private lemma apply_le_of_mem_ekelandCone {φ : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {x y : X}
    (hy : y ∈ ekelandCone φ ε x) : φ y ≤ φ x := by
  change φ y + ε * dist x y ≤ φ x at hy
  have hnonneg : 0 ≤ ε * dist x y := mul_nonneg hε dist_nonneg
  linarith

private lemma isClosed_ekelandCone {φ : X → ℝ} (hlsc : LowerSemicontinuous φ)
    (ε : ℝ) (x : X) : IsClosed (ekelandCone φ ε x) := by
  have h_dist : Continuous (fun z : X => ε * dist x z) :=
    continuous_const.mul (continuous_const.dist continuous_id)
  have h_sum : LowerSemicontinuous (fun z : X => φ z + ε * dist x z) :=
    hlsc.add h_dist.lowerSemicontinuous
  exact h_sum.isClosed_preimage (φ x)

private lemma bddBelow_image_ekelandCone {φ : X → ℝ} (hbdd : BddBelow (range φ))
    (ε : ℝ) (x : X) : BddBelow (φ '' ekelandCone φ ε x) :=
  hbdd.mono (image_subset_range φ (ekelandCone φ ε x))

private lemma exists_ekelandStep (φ : X → ℝ) (ε : ℝ) (n : ℕ) (x : X) :
    ∃ y ∈ ekelandCone φ ε x,
      φ y < sInf (φ '' ekelandCone φ ε x) + 1 / ((n : ℝ) + 1) := by
  have hne : (φ '' ekelandCone φ ε x).Nonempty :=
    ⟨φ x, x, mem_ekelandCone_self φ ε x, rfl⟩
  have hlt : sInf (φ '' ekelandCone φ ε x) <
      sInf (φ '' ekelandCone φ ε x) + 1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨val, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨y, hy, hy_lt⟩

private noncomputable def ekelandStep (φ : X → ℝ) (ε : ℝ) (n : ℕ) (x : X) : X :=
  Classical.choose (exists_ekelandStep φ ε n x)

private lemma ekelandStep_mem (φ : X → ℝ) (ε : ℝ) (n : ℕ) (x : X) :
    ekelandStep φ ε n x ∈ ekelandCone φ ε x :=
  (Classical.choose_spec (exists_ekelandStep φ ε n x)).1

private lemma ekelandStep_lt (φ : X → ℝ) (ε : ℝ) (n : ℕ) (x : X) :
    φ (ekelandStep φ ε n x) < sInf (φ '' ekelandCone φ ε x) + 1 / ((n : ℝ) + 1) :=
  (Classical.choose_spec (exists_ekelandStep φ ε n x)).2

private noncomputable def ekelandSeq (φ : X → ℝ) (ε : ℝ) (u : X) : ℕ → X
  | 0 => u
  | n + 1 => ekelandStep φ ε n (ekelandSeq φ ε u n)

private lemma ekelandSeq_mem_of_le (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (u : X)
    {n m : ℕ} (hnm : n ≤ m) :
    ekelandSeq φ ε u m ∈ ekelandCone φ ε (ekelandSeq φ ε u n) := by
  induction m, hnm using Nat.le_induction with
  | base => exact mem_ekelandCone_self φ ε _
  | succ k _ ih =>
    exact ekelandCone_trans hε ih (ekelandStep_mem φ ε k (ekelandSeq φ ε u k))

private lemma ekelandSeq_dist_succ_lt {φ : X → ℝ} (hbdd : BddBelow (range φ))
    {ε : ℝ} (hε : 0 < ε) (u : X) {n m : ℕ} (hnm : n + 1 ≤ m) :
    dist (ekelandSeq φ ε u m) (ekelandSeq φ ε u (n + 1)) <
      1 / (ε * ((n : ℝ) + 1)) := by
  set x := ekelandSeq φ ε u
  have hm_n1 : x m ∈ ekelandCone φ ε (x (n + 1)) := ekelandSeq_mem_of_le φ hε.le u hnm
  have hm_n : x m ∈ ekelandCone φ ε (x n) :=
    ekelandSeq_mem_of_le φ hε.le u (Nat.le_of_succ_le hnm)
  have hinf_le : sInf (φ '' ekelandCone φ ε (x n)) ≤ φ (x m) :=
    csInf_le (bddBelow_image_ekelandCone hbdd ε (x n)) ⟨x m, hm_n, rfl⟩
  have hstep_lt : φ (x (n + 1)) < sInf (φ '' ekelandCone φ ε (x n)) + 1 / ((n : ℝ) + 1) :=
    ekelandStep_lt φ ε n (x n)
  change φ (x m) + ε * dist (x (n + 1)) (x m) ≤ φ (x (n + 1)) at hm_n1
  have h_mul_lt : ε * dist (x (n + 1)) (x m) < 1 / ((n : ℝ) + 1) := by linarith
  have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dist_comm]
  rw [lt_div_iff₀ (mul_pos hε h_pos)]
  rw [lt_div_iff₀ h_pos] at h_mul_lt
  linarith

end RealEkeland

/-- **Ekeland's Variational Principle** (real-valued form): for a lower semicontinuous function
`φ : X → ℝ` bounded below on a complete metric space `X`, any `ε > 0`, and any point `u : X`,
there exists `v : X` such that `φ v + ε * dist u v ≤ φ u` and `v` strictly minimizes
`w ↦ φ w + ε * dist v w`. -/
theorem ekeland_variational_principle_real {X : Type*} [MetricSpace X] [CompleteSpace X]
    (φ : X → ℝ) (hlsc : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    {ε : ℝ} (hε : 0 < ε) (u : X) :
    ∃ v : X, φ v + ε * dist u v ≤ φ u ∧ ∀ w : X, w ≠ v → φ v < φ w + ε * dist v w := by
  set x := ekelandSeq φ ε u
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε * δ))
    refine ⟨n + 1, fun m hm => (ekelandSeq_dist_succ_lt hbdd hε u hm).trans ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ (mul_pos hε hn_pos)]
    have hn' : 1 / (ε * δ) < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (mul_pos hε hδ)] at hn'
    nlinarith
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_mem : ∀ n : ℕ, v ∈ ekelandCone φ ε (x n) := by
    intro n
    apply (isClosed_ekelandCone hlsc ε (x n)).mem_of_tendsto hv_lim
    rw [eventually_atTop]
    exact ⟨n, fun m hm => ekelandSeq_mem_of_le φ hε.le u hm⟩
  refine ⟨v, hv_mem 0, fun w hw_ne => ?_⟩
  by_contra! hw_le
  have hw_mem_v : w ∈ ekelandCone φ ε v := hw_le
  have hdist_pos : 0 < ε * dist v w := mul_pos hε (dist_pos.mpr hw_ne.symm)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε * dist v w))
  have hw_mem_n : w ∈ ekelandCone φ ε (x n) :=
    ekelandCone_trans hε.le (hv_mem n) hw_mem_v
  have hinf_le : sInf (φ '' ekelandCone φ ε (x n)) ≤ φ w :=
    csInf_le (bddBelow_image_ekelandCone hbdd ε (x n)) ⟨w, hw_mem_n, rfl⟩
  have hv_le_n1 : φ v ≤ φ (x (n + 1)) :=
    apply_le_of_mem_ekelandCone hε.le (hv_mem (n + 1))
  have hstep_lt : φ (x (n + 1)) < sInf (φ '' ekelandCone φ ε (x n)) + 1 / ((n : ℝ) + 1) :=
    ekelandStep_lt φ ε n (x n)
  change φ w + ε * dist v w ≤ φ v at hw_mem_v
  have h_bound : ε * dist v w < 1 / ((n : ℝ) + 1) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hn_pos] at h_bound
  rw [div_lt_iff₀ hdist_pos] at hn
  nlinarith

/-- **Ekeland's Variational Principle** (`Ekeland-Variational-Principle`, Ekeland and Temam 1999,
Chapter I, Section 6.2, Theorem 6.1, pp. 29-30): a proper lower semicontinuous function
`f : X → EReal` bounded below on a complete metric space has, near any `ε`-minimizer `u`,
a point `v` with `f v ≤ f u`, `dist u v ≤ 1`, `f v + ε * dist u v ≤ f u`, and
`f v < f w + ε * dist v w` for all `w ≠ v`. -/
theorem ekeland_variational_principle {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → EReal) (hf : IsProper f) (hlsc : LowerSemicontinuous f)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x) {ε : ℝ} (hε : 0 < ε)
    {u : X} (hu : f u ≤ (⨅ x, f x) + (ε : EReal)) :
    ∃ v : X, f v ≤ f u ∧ dist u v ≤ 1 ∧
      f v + ((ε * dist u v : ℝ) : EReal) ≤ f u ∧
      ∀ w : X, w ≠ v → f v < f w + ((ε * dist v w : ℝ) : EReal) := by
  obtain ⟨m, hm⟩ := hbdd
  obtain ⟨x₀, hx₀_top⟩ := hf.2
  have hinf_ge : (m : EReal) ≤ ⨅ x, f x := le_iInf hm
  have hinf_ne_bot : (⨅ x, f x) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) hinf_ge
  have hinf_le_x₀ : (⨅ x, f x) ≤ f x₀ := iInf_le f x₀
  have hinf_ne_top : (⨅ x, f x) ≠ ⊤ := ne_top_of_le_ne_top hx₀_top hinf_le_x₀
  have hsum_ne_top : (⨅ x, f x) + (ε : EReal) ≠ ⊤ :=
    EReal.add_ne_top hinf_ne_top (EReal.coe_ne_top ε)
  have hu_ne_top : f u ≠ ⊤ := ne_top_of_le_ne_top hsum_ne_top hu
  have hu_ne_bot : f u ≠ ⊥ := hf.1 u
  set D : Set X := {x : X | f x ≤ f u}
  have hD_closed : IsClosed D := hlsc.isClosed_preimage (f u)
  have : CompleteSpace D := hD_closed.completeSpace_coe
  have hD_ne_top : ∀ x : D, f x.1 ≠ ⊤ := fun x => ne_top_of_le_ne_top hu_ne_top x.2
  have hD_ne_bot : ∀ x : D, f x.1 ≠ ⊥ := fun x => hf.1 x.1
  set φ : D → ℝ := fun x => (f x.1).toReal
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    have h_eq : φ ⁻¹' Iic a = Subtype.val ⁻¹' (f ⁻¹' Iic (a : EReal)) := by
      ext x
      simp only [mem_preimage, mem_Iic, φ]
      rw [← EReal.coe_toReal (hD_ne_top x) (hD_ne_bot x), EReal.coe_le_coe_iff, EReal.toReal_coe]
    rw [h_eq]
    exact (hlsc.isClosed_preimage (a : EReal)).preimage continuous_subtype_val
  have hφ_bdd : BddBelow (range φ) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact EReal.toReal_le_toReal (hm x.1) (EReal.coe_ne_bot m) (hD_ne_top x)
  have huD : u ∈ D := by
    change f u ≤ f u
    exact le_rfl
  obtain ⟨v, hv_le, hv_min⟩ :=
    ekeland_variational_principle_real φ hφ_lsc hφ_bdd hε ⟨u, huD⟩
  have hv_ne_top : f v.1 ≠ ⊤ := hD_ne_top v
  have hv_ne_bot : f v.1 ≠ ⊥ := hD_ne_bot v
  have hv_dist : dist (⟨u, huD⟩ : D) v = dist u v.1 := rfl
  rw [hv_dist] at hv_le
  have hv_ereal_le : f v.1 + ((ε * dist u v.1 : ℝ) : EReal) ≤ f u := by
    rw [← EReal.coe_toReal hv_ne_top hv_ne_bot, ← EReal.coe_toReal hu_ne_top hu_ne_bot,
      ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr hv_le
  have hdist_le_one : dist u v.1 ≤ 1 := by
    have hinf_le_v : (⨅ x, f x).toReal ≤ (f v.1).toReal :=
      EReal.toReal_le_toReal (iInf_le f v.1) hinf_ne_bot hv_ne_top
    have hu_le_inf : (f u).toReal ≤ (⨅ x, f x).toReal + ε := by
      have h1 : (f u).toReal ≤ ((⨅ x, f x) + (ε : EReal)).toReal :=
        EReal.toReal_le_toReal hu hu_ne_bot hsum_ne_top
      rwa [EReal.toReal_add hinf_ne_top hinf_ne_bot (EReal.coe_ne_top ε) (EReal.coe_ne_bot ε),
        EReal.toReal_coe] at h1
    have hmul : ε * dist u v.1 ≤ ε * 1 := by
      change φ v + ε * dist u v.1 ≤ φ ⟨u, huD⟩ at hv_le
      simp only [φ] at hv_le
      linarith
    exact le_of_mul_le_mul_left hmul hε
  refine ⟨v.1, v.2, hdist_le_one, hv_ereal_le, fun w hw_ne => ?_⟩
  by_cases hwD : f w ≤ f u
  · have hw_sub_ne : (⟨w, hwD⟩ : D) ≠ v := by
      intro h_eq
      exact hw_ne (congrArg Subtype.val h_eq)
    have h_strict := hv_min ⟨w, hwD⟩ hw_sub_ne
    have hw_dist : dist v ⟨w, hwD⟩ = dist v.1 w := rfl
    rw [hw_dist] at h_strict
    change (f v.1).toReal < (f w).toReal + ε * dist v.1 w at h_strict
    have hw_ne_top : f w ≠ ⊤ := hD_ne_top ⟨w, hwD⟩
    have hw_ne_bot : f w ≠ ⊥ := hD_ne_bot ⟨w, hwD⟩
    rw [← EReal.coe_toReal hv_ne_top hv_ne_bot, ← EReal.coe_toReal hw_ne_top hw_ne_bot,
      ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr h_strict
  · have hwD' : f u < f w := not_le.mp hwD
    have h_lt : f v.1 < f w := v.2.trans_lt hwD'
    have h_nonneg : (0 : EReal) ≤ ((ε * dist v.1 w : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg hε.le dist_nonneg)
    have h_le_add : f w ≤ f w + ((ε * dist v.1 w : ℝ) : EReal) := by
      conv_lhs => rw [← add_zero (f w)]
      exact add_le_add le_rfl h_nonneg
    exact h_lt.trans_le h_le_add

/-- **Caristi's Fixed Point Theorem** (`Caristi-Fixed-Point`): on a complete nonempty metric space,
any self-map `T : X → X` satisfying `dist x (T x) ≤ φ x - φ (T x)` for a lower semicontinuous
function `φ : X → ℝ` bounded below has a fixed point. -/
theorem caristi_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → X) (φ : X → ℝ) (hlsc : LowerSemicontinuous φ)
    (hbdd : BddBelow (Set.range φ))
    (hT : ∀ x : X, dist x (T x) ≤ φ x - φ (T x)) :
    ∃ x : X, T x = x := by
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨v, _, hv⟩ := ekeland_variational_principle_real φ hlsc hbdd one_pos u
  refine ⟨v, ?_⟩
  by_contra hne
  have h1 : φ v < φ (T v) + 1 * dist v (T v) := hv (T v) hne
  have h2 : dist v (T v) ≤ φ v - φ (T v) := hT v
  linarith

/-- If `v` minimizes the Ekeland-perturbed functional `w ↦ f w + ε * dist v w` and `f` is
Gâteaux-differentiable at `v` with derivative `f' v ∈ StrongDual ℝ E`, then `‖f' v‖ ≤ ε`
(Ekeland and Temam 1999, Chapter I, Section 6.2, eq. (6.11)-(6.13), p. 30). -/
private lemma norm_gateaux_le_of_ekeland {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → StrongDual ℝ E}
    {v : E} {ε : ℝ} (hε : 0 ≤ ε)
    (hmin : ∀ w : E, f v ≤ f w + ε * dist v w)
    (hderiv : ∀ w : E, HasDerivAt (fun t : ℝ => f (v + t • w)) (f' v w) 0) :
    ‖f' v‖ ≤ ε := by
  have h_lower : ∀ w : E, -(ε * ‖w‖) ≤ f' v w := by
    intro w
    have h_tendsto : Tendsto (fun t : ℝ => t⁻¹ • (f (v + (0 + t) • w) - f (v + (0 : ℝ) • w)))
        (𝓝[>] 0) (𝓝 (f' v w)) :=
      (hderiv w).tendsto_slope_zero_right
    refine ge_of_tendsto h_tendsto (eventually_nhdsWithin_of_forall fun t ht => ?_)
    change 0 < t at ht
    have hvw := hmin (v + t • w)
    have hdist : dist v (v + t • w) = t * ‖w‖ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    rw [hdist] at hvw
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound (f' v) hε (fun w => ?_)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨h_lower w, ?_⟩
  have h_neg := h_lower (-w)
  simp only [norm_neg, map_neg] at h_neg
  linarith

/-- **Existence of an Almost-Critical Minimizing Sequence** (`Almost-Critical-Minimizing-Sequence`,
Ekeland and Temam 1999, Chapter I, Section 6.2, Corollary 6.1, p. 30): a Gâteaux-differentiable
lower semicontinuous function `f : E → ℝ` bounded below on a Banach space `E` has a minimizing
sequence `u : ℕ → E` whose Gâteaux derivatives `f' (u n)` tend to zero in dual norm. -/
theorem almost_critical_minimizing_sequence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (f' : E → StrongDual ℝ E) (hlsc : LowerSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hderiv : ∀ x v : E, HasDerivAt (fun t : ℝ => f (x + t • v)) (f' x v) 0) :
    ∃ u : ℕ → E,
      Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (sInf (Set.range f))) ∧
      Filter.Tendsto (fun n => ‖f' (u n)‖) Filter.atTop (nhds 0) := by
  have hex : ∀ n : ℕ, ∃ v : E,
      sInf (range f) ≤ f v ∧
      f v ≤ sInf (range f) + 1 / ((n : ℝ) + 1) ∧
      ‖f' v‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hne : (range f).Nonempty := range_nonempty f
    have hlt : sInf (range f) < sInf (range f) + ε := by linarith
    obtain ⟨_, ⟨x, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt hne hlt
    obtain ⟨v, hv_le, hv_min⟩ := ekeland_variational_principle_real f hlsc hbdd hε x
    have hv_min_all : ∀ w : E, f v ≤ f w + ε * dist v w := by
      intro w
      by_cases hw : w = v
      · subst hw; simp
      · exact (hv_min w hw).le
    have h_inf_le : sInf (range f) ≤ f v := csInf_le hbdd (mem_range_self v)
    have h_fv_le : f v ≤ sInf (range f) + ε := by
      have : 0 ≤ ε * dist x v := mul_nonneg hε.le dist_nonneg
      linarith
    exact ⟨v, h_inf_le, h_fv_le, norm_gateaux_le_of_ekeland hε.le hv_min_all (hderiv v)⟩
  choose u hu_lower hu_upper hu_norm using hex
  have h_inv_tendsto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_lower hu_upper
    simpa only [add_zero] using tendsto_const_nhds.add h_inv_tendsto
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h_inv_tendsto (fun n => norm_nonneg _) hu_norm

end AnalysisBase.Convex
