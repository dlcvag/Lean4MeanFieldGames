/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Marcinkiewicz

/-!
# Weak `Lᵖ` Spaces

This module defines the weak `Lᵖ` quasi-norm `eLpNormWeak` and membership predicate `MemWeakLp`,
and proves Chebyshev's bound by `eLpNorm`, homogeneity under scalar multiplication, and the
quasi-triangle inequality with constant `2` for `1 ≤ p < ∞`.

Ported and refactored onto Mathlib's `eLpNorm` and `MemLp` from `LpSpaces/WeakLp.lean`
(`eLpNormWeak`, `MemWeakLp`, `eLpNormWeak_top_eq`, `eLpNormWeak_of_ne_top`,
`mul_distribFun_pow_le_eLpNormWeak`, `eLpNormWeak_le_eLpNorm`, `MemLp.toMemWeakLp`,
`eLpNormWeak_add_le`, `eLpNormWeak_const_smul`).

## Main definitions

* `AnalysisBase.Lp.eLpNormWeak`: `⨆ t, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)` for `p ≠ ∞`,
  and `eLpNormEssSup f μ` for `p = ∞`.
* `AnalysisBase.Lp.MemWeakLp`: `AEStronglyMeasurable f μ ∧ eLpNormWeak p f μ < ∞`.

## Main results

* `AnalysisBase.Lp.eLpNormWeak_top_eq`: `eLpNormWeak ∞ f μ = eLpNormEssSup f μ`.
* `AnalysisBase.Lp.eLpNormWeak_of_ne_top`: unfolds `eLpNormWeak` for `p ≠ ∞` to the exact
  expression used inline in `AnalysisBase.Lp.Marcinkiewicz`.
* `AnalysisBase.Lp.mul_meas_lt_pow_le_eLpNormWeak`: defining supremum bound.
* `AnalysisBase.Lp.eLpNormWeak_le_eLpNorm`: Chebyshev bound `eLpNormWeak p f μ ≤ eLpNorm f p μ`.
* `AnalysisBase.Lp.MemLp.memWeakLp`: `Lᵖ(μ) ⊆ L^{p,∞}(μ)`.
* `AnalysisBase.Lp.eLpNormWeak_const_smul`: homogeneity `eLpNormWeak p (c • f) μ = ‖c‖ₑ * ...`.
* `AnalysisBase.Lp.eLpNormWeak_add_le`: quasi-triangle inequality with constant `2` (`1 ≤ p < ∞`).
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Weak-`Lᵖ` quasi-norm** (ported from `LpSpaces/WeakLp.lean`, `eLpNormWeak`).

For `p ≠ ∞`, `eLpNormWeak p f μ = ⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)`,
matching the inline expression in `AnalysisBase.Lp.Marcinkiewicz`. At `p = ∞`,
`eLpNormWeak ∞ f μ = eLpNormEssSup f μ`. -/
def eLpNormWeak {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ContinuousENorm F]
    (p : ℝ≥0∞) (f : α → F) (μ : Measure α) : ℝ≥0∞ :=
  if p = ∞ then eLpNormEssSup f μ
  else ⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)

/-- **Membership in weak `Lᵖ`** (ported from `LpSpaces/WeakLp.lean`, `MemWeakLp`). -/
def MemWeakLp {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ContinuousENorm F]
    (p : ℝ≥0∞) (f : α → F) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ eLpNormWeak p f μ < ∞

/-- At `p = ∞`, the weak-`Lᵖ` quasi-norm equals the essential supremum
(ported from `LpSpaces/WeakLp.lean`, `eLpNormWeak_top_eq`). -/
theorem eLpNormWeak_top_eq {α F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ContinuousENorm F] (f : α → F) (μ : Measure α) :
    eLpNormWeak ∞ f μ = eLpNormEssSup f μ := by
  simp [eLpNormWeak]

/-- For `p ≠ ∞`, `eLpNormWeak p f μ` unfolds to `⨆ t, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)`,
the exact expression used in `AnalysisBase.Lp.Marcinkiewicz.lp_subset_weak_lp`
(ported from `LpSpaces/WeakLp.lean`, `eLpNormWeak_of_ne_top`). -/
theorem eLpNormWeak_of_ne_top {α F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ContinuousENorm F] {p : ℝ≥0∞} (hp_top : p ≠ ∞) (f : α → F) (μ : Measure α) :
    eLpNormWeak p f μ = ⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal) := by
  simp [eLpNormWeak, hp_top]

/-- Defining supremum bound for `eLpNormWeak`
(ported from `LpSpaces/WeakLp.lean`, `mul_distribFun_pow_le_eLpNormWeak`). -/
theorem mul_meas_lt_pow_le_eLpNormWeak {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F] {p : ℝ≥0∞} (hp_top : p ≠ ∞)
    (f : α → F) (t : ℝ≥0∞) :
    t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal) ≤ eLpNormWeak p f μ := by
  rw [eLpNormWeak_of_ne_top hp_top]
  exact le_iSup (fun s : ℝ≥0∞ => s * μ {x | s < ‖f x‖ₑ} ^ (1 / p.toReal)) t

/-- **Chebyshev bound `eLpNormWeak p f μ ≤ eLpNorm f p μ`** for `0 < p < ∞`
(ported from `LpSpaces/WeakLp.lean`, `eLpNormWeak_le_eLpNorm`). -/
theorem eLpNormWeak_le_eLpNorm {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (f : α → F) :
    eLpNormWeak p f μ ≤ eLpNorm f p μ := by
  rw [eLpNormWeak_of_ne_top hp_top]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hp_nonneg : (0 : ℝ) ≤ 1 / p.toReal := div_nonneg zero_le_one hp_pos.le
  refine iSup_le fun t => ?_
  have hcheb : t ^ p.toReal * μ {x | t < ‖f x‖ₑ} ≤ eLpNorm f p μ ^ p.toReal := by
    calc t ^ p.toReal * μ {x | t < ‖f x‖ₑ}
        ≤ t ^ p.toReal * μ {x | t ≤ ‖f x‖ₑ} := by gcongr; exact le_of_lt
      _ ≤ eLpNorm f p μ ^ p.toReal := mul_meas_ge_le_pow_eLpNorm' μ hp₀ hp_top t
  have hraised := ENNReal.rpow_le_rpow hcheb hp_nonneg
  have hRHS : (eLpNorm f p μ ^ p.toReal) ^ (1 / p.toReal) = eLpNorm f p μ := by
    rw [← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]
  have hLHS : (t ^ p.toReal * μ {x | t < ‖f x‖ₑ}) ^ (1 / p.toReal) =
      t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_nonneg, ← ENNReal.rpow_mul,
      one_div, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]
  rwa [hLHS, hRHS] at hraised

/-- **Embedding `Lᵖ(μ) ⊆ L^{p,∞}(μ)`** for `0 < p < ∞`
(ported from `LpSpaces/WeakLp.lean`, `MemLp.toMemWeakLp`; uses
`AnalysisBase.Lp.lp_subset_weak_lp`). -/
theorem MemLp.memWeakLp {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    {f : α → F} (hf : MemLp f p μ) :
    MemWeakLp p f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNormWeak_of_ne_top hp_top]
  exact (lp_subset_weak_lp hp₀ hp_top hf).2.2

/-- **Homogeneity of the weak-`Lᵖ` quasi-norm** for `p ≠ 0`
(ported from `LpSpaces/WeakLp.lean`, `eLpNormWeak_const_smul`). -/
theorem eLpNormWeak_const_smul {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (c : ℝ) (f : α → F) :
    eLpNormWeak p (c • f) μ = ‖c‖ₑ * eLpNormWeak p f μ := by
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [eLpNormWeak_top_eq, eLpNormWeak_top_eq]
    exact eLpNormEssSup_const_smul c f
  rw [eLpNormWeak_of_ne_top hp_top, eLpNormWeak_of_ne_top hp_top]
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, Pi.zero_def, enorm_zero, zero_mul]
    refine le_antisymm ?_ bot_le
    refine iSup_le fun t => ?_
    by_cases ht : t = 0
    · simp [ht]
    · have hset : {x : α | t < (0 : ℝ≥0∞)} = ∅ := by
        ext x
        simp
      rw [hset, measure_empty, ENNReal.zero_rpow_of_pos
        (one_div_pos.mpr (ENNReal.toReal_pos hp₀ hp_top)), mul_zero]
  have hc₀ : ‖c‖ₑ ≠ 0 := by simp [hc]
  have hc_top : ‖c‖ₑ ≠ ∞ := enorm_ne_top
  have hdist_eq : ∀ t : ℝ≥0∞, μ {x | t < ‖(c • f) x‖ₑ} = μ {x | t / ‖c‖ₑ < ‖f x‖ₑ} := by
    intro t
    congr 1
    ext x
    simp only [Pi.smul_apply, enorm_smul, Set.mem_ofPred_eq]
    rw [ENNReal.div_lt_iff (Or.inl hc₀) (Or.inl hc_top), mul_comm]
  have hreparam :
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖(c • f) x‖ₑ} ^ (1 / p.toReal)) =
        ⨆ s : ℝ≥0∞, (‖c‖ₑ * s) * μ {x | s < ‖f x‖ₑ} ^ (1 / p.toReal) := by
    refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun s => ?_)
    · have hmul : ‖c‖ₑ * (t / ‖c‖ₑ) = t := ENNReal.mul_div_cancel hc₀ hc_top
      calc t * μ {x | t < ‖(c • f) x‖ₑ} ^ (1 / p.toReal)
          = (‖c‖ₑ * (t / ‖c‖ₑ)) * μ {x | t / ‖c‖ₑ < ‖f x‖ₑ} ^ (1 / p.toReal) := by
            rw [hdist_eq t, hmul]
        _ ≤ ⨆ s : ℝ≥0∞, (‖c‖ₑ * s) * μ {x | s < ‖f x‖ₑ} ^ (1 / p.toReal) :=
            le_iSup (fun s : ℝ≥0∞ => (‖c‖ₑ * s) * μ {x | s < ‖f x‖ₑ} ^ (1 / p.toReal)) (t / ‖c‖ₑ)
    · have hdiv : (‖c‖ₑ * s) / ‖c‖ₑ = s := by
        rw [mul_comm]
        exact ENNReal.mul_div_cancel_right hc₀ hc_top
      calc (‖c‖ₑ * s) * μ {x | s < ‖f x‖ₑ} ^ (1 / p.toReal)
          = (‖c‖ₑ * s) * μ {x | ‖c‖ₑ * s < ‖(c • f) x‖ₑ} ^ (1 / p.toReal) := by
            rw [hdist_eq (‖c‖ₑ * s), hdiv]
        _ ≤ ⨆ r : ℝ≥0∞, r * μ {x | r < ‖(c • f) x‖ₑ} ^ (1 / p.toReal) :=
            le_iSup (fun r : ℝ≥0∞ => r * μ {x | r < ‖(c • f) x‖ₑ} ^ (1 / p.toReal)) (‖c‖ₑ * s)
  rw [hreparam, ENNReal.mul_iSup]
  refine iSup_congr fun s => ?_
  ring

/-- **Quasi-triangle inequality for the weak-`Lᵖ` quasi-norm** for `1 ≤ p < ∞`, with constant `2`
(ported from `LpSpaces/WeakLp.lean`, `eLpNormWeak_add_le`). -/
theorem eLpNormWeak_add_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ESeminormedAddCommMonoid F]
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞) (f g : α → F) :
    eLpNormWeak p (fun x => f x + g x) μ ≤ 2 * (eLpNormWeak p f μ + eLpNormWeak p g μ) := by
  have hp₀ : p ≠ 0 := by
    intro h; rw [h] at hp_one; exact absurd hp_one (by simp)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hp_one_real : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp_one
  have hq_nn : (0 : ℝ) ≤ 1 / p.toReal := div_nonneg zero_le_one hp_pos.le
  have hq_le_one : 1 / p.toReal ≤ 1 := by
    rw [div_le_one hp_pos]; exact hp_one_real
  rw [eLpNormWeak_of_ne_top hp_top]
  refine iSup_le fun t => ?_
  have hsub : {x | t < ‖f x + g x‖ₑ} ⊆ {x | t / 2 < ‖f x‖ₑ} ∪ {x | t / 2 < ‖g x‖ₑ} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra h
    push Not at h
    have htri : ‖f x + g x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ := enorm_add_le (f x) (g x)
    have hle : ‖f x‖ₑ + ‖g x‖ₑ ≤ t := by
      calc ‖f x‖ₑ + ‖g x‖ₑ ≤ t / 2 + t / 2 := add_le_add h.1 h.2
        _ = t := ENNReal.add_halves t
    exact not_lt.mpr (htri.trans hle) hx
  have hdist : μ {x | t < ‖f x + g x‖ₑ} ≤ μ {x | t / 2 < ‖f x‖ₑ} + μ {x | t / 2 < ‖g x‖ₑ} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hdist_rpow :
      μ {x | t < ‖f x + g x‖ₑ} ^ (1 / p.toReal) ≤
        μ {x | t / 2 < ‖f x‖ₑ} ^ (1 / p.toReal) + μ {x | t / 2 < ‖g x‖ₑ} ^ (1 / p.toReal) :=
    (ENNReal.rpow_le_rpow hdist hq_nn).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hq_nn hq_le_one)
  have ht_decomp : t = 2 * (t / 2) := by
    rw [ENNReal.mul_div_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
  calc t * μ {x | t < ‖f x + g x‖ₑ} ^ (1 / p.toReal)
      ≤ t * (μ {x | t / 2 < ‖f x‖ₑ} ^ (1 / p.toReal) +
          μ {x | t / 2 < ‖g x‖ₑ} ^ (1 / p.toReal)) := by gcongr
    _ = 2 * ((t / 2) * μ {x | t / 2 < ‖f x‖ₑ} ^ (1 / p.toReal) +
          (t / 2) * μ {x | t / 2 < ‖g x‖ₑ} ^ (1 / p.toReal)) := by
        rw [← mul_add, ← mul_assoc, ← ht_decomp]
    _ ≤ 2 * (eLpNormWeak p f μ + eLpNormWeak p g μ) := by
        gcongr
        · exact mul_meas_lt_pow_le_eLpNormWeak hp_top f _
        · exact mul_meas_lt_pow_le_eLpNormWeak hp_top g _

end AnalysisBase.Lp
