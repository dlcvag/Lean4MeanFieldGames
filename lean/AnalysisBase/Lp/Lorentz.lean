/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.WeakLp
import AnalysisBase.Lp.Marcinkiewicz

/-!
# Lorentz Spaces `L^{p,q}`

This module defines the Lorentz quasi-norm `eLpNormLorentz` and membership predicate `MemLorentz`
in terms of the distribution function, and proves that `L^{p,∞}` coincides with weak `Lᵖ` and that
`L^{p,p}` coincides with `Lᵖ` (with equal norms) for `1 ≤ p < ∞`.

Ported and refactored onto Mathlib's `eLpNorm` and `MemLp` from `LpSpaces/Lorentz.lean`
(`eLpNormLorentz`, `MemLorentz`, `eLpNormLorentz_top_eq`, `eLpNormLorentz_of_ne_top`,
`eLpNormLorentz_self`).

## Main definitions

* `AnalysisBase.Lp.eLpNormLorentz`: for `q = ∞`, `eLpNormWeak p f μ`; for `p, q ≠ 0` and `q ≠ ∞`,
  `(q * ∫_{(0, ∞)} (t * μ {x | t < ‖f x‖ₑ} ^ (1/p))^q * t⁻¹ dt) ^ (1/q)`.
* `AnalysisBase.Lp.MemLorentz`: `AEStronglyMeasurable f μ ∧ eLpNormLorentz p q f μ < ∞`.

## Main results

* `AnalysisBase.Lp.eLpNormLorentz_top_eq`: `eLpNormLorentz p ∞ f μ = eLpNormWeak p f μ`.
* `AnalysisBase.Lp.memLorentz_top_iff`: `MemLorentz p ∞ f μ ↔ MemWeakLp p f μ`.
* `AnalysisBase.Lp.eLpNormLorentz_of_ne_top`: explicit integral formula for `p, q ≠ 0`, `q ≠ ∞`.
* `AnalysisBase.Lp.eLpNormLorentz_self`: `eLpNormLorentz p p f μ = eLpNorm f p μ` for `1 ≤ p < ∞`.
* `AnalysisBase.Lp.memLorentz_self_iff`: `MemLorentz p p f μ ↔ MemLp f p μ` for `1 ≤ p < ∞`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Lorentz `L^{p,q}` quasi-norm** in distribution-function form
(ported from `LpSpaces/Lorentz.lean`, `eLpNormLorentz`).

For `q = ∞` this equals `eLpNormWeak p f μ`. For `p, q ≠ 0` and `q ≠ ∞`, it is
`(q * ∫_{(0, ∞)} (t * μ {x | t < ‖f x‖ₑ} ^ (1 / p)) ^ q * t⁻¹ dt) ^ (1 / q)`. -/
def eLpNormLorentz {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (p q : ℝ≥0∞) (f : α → F) (μ : Measure α) : ℝ≥0∞ :=
  if q = ∞ then eLpNormWeak p f μ
  else if q = 0 ∨ p = 0 then 0
  else
    (ENNReal.ofReal q.toReal *
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal t *
          μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p.toReal)) ^ q.toReal *
          ENNReal.ofReal t⁻¹) ^ (1 / q.toReal)

/-- **Membership in Lorentz `L^{p,q}`** (ported from `LpSpaces/Lorentz.lean`, `MemLorentz`). -/
def MemLorentz {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (p q : ℝ≥0∞) (f : α → F) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ eLpNormLorentz p q f μ < ∞

/-- At `q = ∞`, the Lorentz quasi-norm coincides with the weak-`Lᵖ` quasi-norm
(ported from `LpSpaces/Lorentz.lean`, `eLpNormLorentz_top_eq`). -/
theorem eLpNormLorentz_top_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (p : ℝ≥0∞) (f : α → F) (μ : Measure α) :
    eLpNormLorentz p ∞ f μ = eLpNormWeak p f μ := by
  simp [eLpNormLorentz]

/-- Membership in `L^{p,∞}` coincides with membership in weak `Lᵖ`. -/
theorem memLorentz_top_iff {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (p : ℝ≥0∞) (f : α → F) (μ : Measure α) :
    MemLorentz p ∞ f μ ↔ MemWeakLp p f μ := by
  simp [MemLorentz, MemWeakLp, eLpNormLorentz_top_eq]

/-- Explicit integral formula for `eLpNormLorentz` when `p ≠ 0`, `q ≠ 0`, and `q ≠ ∞`
(ported from `LpSpaces/Lorentz.lean`, `eLpNormLorentz_of_ne_top`). -/
theorem eLpNormLorentz_of_ne_top {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {p q : ℝ≥0∞} (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hq_top : q ≠ ∞)
    (f : α → F) (μ : Measure α) :
    eLpNormLorentz p q f μ =
      (ENNReal.ofReal q.toReal *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal t *
            μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p.toReal)) ^ q.toReal *
            ENNReal.ofReal t⁻¹) ^ (1 / q.toReal) := by
  simp [eLpNormLorentz, hp₀, hq₀, hq_top]

/-- **Diagonal Lorentz identity `L^{p,p} = Lᵖ`** for `1 ≤ p < ∞`
(ported from `LpSpaces/Lorentz.lean`, `eLpNormLorentz_self`; uses
`AnalysisBase.Lp.lp_norm_distribution_function`). -/
theorem eLpNormLorentz_self {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNormLorentz p p f μ = eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := by
    intro h; rw [h] at hp_one; exact absurd hp_one (by simp)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  rw [eLpNormLorentz_of_ne_top hp₀ hp₀ hp_top f μ]
  have hintegrand_eq :
      ∀ t ∈ Set.Ioi (0 : ℝ),
        (ENNReal.ofReal t *
            μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p.toReal)) ^ p.toReal *
          ENNReal.ofReal t⁻¹ =
        μ {x | t < ‖f x‖} * ENNReal.ofReal (t ^ (p.toReal - 1)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have ht_nn : 0 ≤ t := ht_pos.le
    have hset : {x | ENNReal.ofReal t < ‖f x‖ₑ} = {x | t < ‖f x‖} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← ofReal_norm]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_nn
    rw [hset, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg ht_nn hp_pos.le]
    have h_real_mul : t ^ p.toReal * t⁻¹ = t ^ (p.toReal - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
      ring_nf
    have h_ofReal_mul :
        ENNReal.ofReal (t ^ p.toReal) * ENNReal.ofReal t⁻¹ =
          ENNReal.ofReal (t ^ (p.toReal - 1)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_nn _), h_real_mul]
    calc ENNReal.ofReal (t ^ p.toReal) * μ {x | t < ‖f x‖} * ENNReal.ofReal t⁻¹
        = (ENNReal.ofReal (t ^ p.toReal) * ENNReal.ofReal t⁻¹) * μ {x | t < ‖f x‖} := by ring
      _ = ENNReal.ofReal (t ^ (p.toReal - 1)) * μ {x | t < ‖f x‖} := by rw [h_ofReal_mul]
      _ = μ {x | t < ‖f x‖} * ENNReal.ofReal (t ^ (p.toReal - 1)) := by ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hintegrand_eq]
  have hlayer := lp_norm_distribution_function (μ := μ) hp_pos hf
  rw [← hlayer, hp_ofReal, ← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]

/-- Membership in `L^{p,p}` coincides with membership in `Lᵖ` for `1 ≤ p < ∞`. -/
theorem memLorentz_self_iff {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : α → F} :
    MemLorentz p p f μ ↔ MemLp f p μ := by
  constructor
  · rintro ⟨hf_meas, hf_lt⟩
    rw [eLpNormLorentz_self hp_one hp_top hf_meas] at hf_lt
    exact hf_lt
  · intro hf
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eLpNormLorentz_self hp_one hp_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top

end AnalysisBase.Lp
