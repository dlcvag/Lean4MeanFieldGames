/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.SobolevInequalities

/-!
# Isoperimetric inequalities

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 5.11 (p. 217), for dimension `d ≥ 2`:

* (i) `AnalysisBase.BoundedVariation.isoperimetric_inequality`:
  `ℒᵈ(E)^(1 - 1/d) ≤ C₁ ‖∂E‖(ℝᵈ)`;
* (ii) `AnalysisBase.BoundedVariation.relative_isoperimetric_inequality`: for each ball `B(x, r)`,
  `min {ℒᵈ(B ∩ E), ℒᵈ(B - E)}^(1 - 1/d) ≤ 2 C₂ ‖∂E‖(B)`.

The perimeter `‖∂E‖(U)` is `variation U (E.indicator 1)`, the variation of the indicator of `E` on
the open set `U` (the book's `‖Dχ_E‖(U)`). The constants are those of `bv_sobolev_inequality` and
`bv_poincare_ball`, and the proofs are the book's: apply those with `f = χ_E`.

Differences from the book, which assumes `E` is a bounded set of finite perimeter in `ℝⁿ`.
In (i), `E` is a bounded measurable set with `variation univ (χ_E) < ⊤`, as in the book. In (ii),
only measurability of `E` is assumed: if `‖∂E‖(B) = ⊤` the right-hand side is `⊤` and there is
nothing to prove, so neither boundedness nor finite perimeter is needed. Balls are the open balls
`Metric.ball x r`, those of `bv_poincare_ball`.
-/

set_option autoImplicit false

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

private lemma one_div_toReal_conjExponent {d : ℕ} (hd : 2 ≤ d) :
    1 / (((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)).toReal) = 1 - 1 / (d : ℝ) := by
  have h1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le h1 (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_one]
  have : (d : ℝ) - 1 ≠ 0 := by linarith
  have : (d : ℝ) ≠ 0 := by linarith
  field_simp

private lemma conj_ne {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) ≠ 0 ∧ ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) ≠ ∞ := by
  have h1 : (1 : ℝ≥0∞) < d := by exact_mod_cast (by omega : 1 < d)
  constructor
  · exact (ENNReal.div_pos (by simp; omega) (by simp)).ne'
  · exact ENNReal.div_ne_top (by simp) (tsub_pos_of_lt h1).ne'

/-- **Isoperimetric inequality** (Evans–Gariepy, Theorem 5.11(i), p. 217). For `d ≥ 2` there is
`C₁ > 0` such that every bounded measurable `S ⊆ ℝᵈ` of finite perimeter satisfies
`ℒᵈ(S)^(1 - 1/d) ≤ C₁ ‖∂S‖(ℝᵈ)`, where `‖∂S‖(ℝᵈ) = variation univ (χ_S)`. -/
theorem isoperimetric_inequality {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ S : Set (E d), MeasurableSet S → Bornology.IsBounded S →
      variation univ (S.indicator (fun _ => (1 : ℝ))) < ⊤ →
        volume S ^ (1 - 1 / (d : ℝ)) ≤
          ENNReal.ofReal C₁ * variation univ (S.indicator (fun _ => (1 : ℝ))) := by
  obtain ⟨C₁, hC₁, h⟩ := bv_sobolev_inequality hd
  refine ⟨C₁, hC₁, fun S hS hb hvar => ?_⟩
  have hfin : volume S < ⊤ := hb.measure_lt_top
  have hint : Integrable (S.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  have := h _ ⟨integrableOn_univ.2 hint, hvar⟩
  rw [eLpNorm_indicator_const hS.nullMeasurableSet (conj_ne hd).1 (conj_ne hd).2,
    one_div_toReal_conjExponent hd] at this
  simpa using this

/-- A function that is `≥ 1/2` in absolute value on a measurable set `T` has `L^p(ν)` norm at
least `2⁻¹ ν(T)^(1/p)`, for `p = d/(d-1)`. -/
private lemma half_mul_le_eLpNorm {d : ℕ} (hd : 2 ≤ d) (ν : Measure (E d)) {T : Set (E d)}
    (hT : MeasurableSet T) {g : E d → ℝ} (hg : ∀ y ∈ T, 1 / 2 ≤ |g y|) :
    2⁻¹ * ν T ^ (1 - 1 / (d : ℝ)) ≤ eLpNorm g ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) ν := by
  have hind : eLpNorm (T.indicator (fun _ => (1 / 2 : ℝ))) ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) ν =
      2⁻¹ * ν T ^ (1 - 1 / (d : ℝ)) := by
    rw [eLpNorm_indicator_const hT.nullMeasurableSet (conj_ne hd).1 (conj_ne hd).2,
      one_div_toReal_conjExponent hd]
    congr 1
    rw [Real.enorm_eq_ofReal (by norm_num), one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [← hind]
  refine eLpNorm_mono_ae ((aestronglyMeasurable_const.indicator hT)) (Filter.Eventually.of_forall
    fun y => ?_)
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    simpa using hg y hy
  · rw [indicator_of_notMem hy]; simp

/-- **Relative isoperimetric inequality** (Evans–Gariepy, Theorem 5.11(ii), p. 217). For `d ≥ 2`
there is `C₂ > 0` such that for every measurable `S ⊆ ℝᵈ` and every open ball `B(x, r)`,
`min {ℒᵈ(B ∩ S), ℒᵈ(B - S)}^(1 - 1/d) ≤ 2 C₂ ‖∂S‖(B)`, with `‖∂S‖(B) = variation B (χ_S)`.
(No boundedness or finite perimeter of `S` is assumed: if `‖∂S‖(B) = ⊤` the inequality is
trivial.) -/
theorem relative_isoperimetric_inequality {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (x : E d) {r : ℝ}, 0 < r → ∀ S : Set (E d), MeasurableSet S →
      (min (volume (ball x r ∩ S)) (volume (ball x r \ S))) ^ (1 - 1 / (d : ℝ)) ≤
        ENNReal.ofReal (2 * C₂) * variation (ball x r) (S.indicator (fun _ => (1 : ℝ))) := by
  obtain ⟨C₂, hC₂, h⟩ := bv_poincare_ball hd
  refine ⟨C₂, hC₂, fun x r hr S hS => ?_⟩
  set V := variation (ball x r) (S.indicator (fun _ => (1 : ℝ))) with hV
  by_cases hVtop : V = ⊤
  · rw [hVtop, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top
  have hloc : LocallyIntegrableOn (S.indicator (fun _ => (1 : ℝ))) (ball x r) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hS).locallyIntegrableOn _
  have hP := (h x hr hloc (lt_top_iff_ne_top.2 hVtop)).2
  set a := ⨍ z in ball x r, S.indicator (fun _ => (1 : ℝ)) z with ha
  have hmin1 : min (volume (ball x r ∩ S)) (volume (ball x r \ S)) ≤ volume (ball x r ∩ S) :=
    min_le_left _ _
  have hmin2 : min (volume (ball x r ∩ S)) (volume (ball x r \ S)) ≤ volume (ball x r \ S) :=
    min_le_right _ _
  have hq : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hlow : 2⁻¹ * (min (volume (ball x r ∩ S)) (volume (ball x r \ S))) ^ (1 - 1 / (d : ℝ)) ≤
      eLpNorm (fun y => S.indicator (fun _ => (1 : ℝ)) y - a) ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1))
        (volume.restrict (ball x r)) := by
    by_cases ha2 : a ≤ 1 / 2
    · refine le_trans ?_ (half_mul_le_eLpNorm hd _ hS (fun y hy => ?_))
      · have e : (volume.restrict (ball x r)) S = volume (ball x r ∩ S) := by
          rw [Measure.restrict_apply hS, inter_comm]
        rw [e]
        gcongr
      · rw [indicator_of_mem hy, abs_of_nonneg (by linarith)]; linarith
    · rw [not_le] at ha2
      refine le_trans ?_ (half_mul_le_eLpNorm hd _ hS.compl (fun y hy => ?_))
      · have e : (volume.restrict (ball x r)) Sᶜ = volume (ball x r \ S) := by
          rw [Measure.restrict_apply hS.compl, inter_comm]; rfl
        rw [e]
        gcongr
      · rw [indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg (by linarith)]; linarith
  have hfin : 2⁻¹ * (min (volume (ball x r ∩ S)) (volume (ball x r \ S))) ^ (1 - 1 / (d : ℝ)) ≤
      ENNReal.ofReal C₂ * V := hlow.trans hP
  calc (min (volume (ball x r ∩ S)) (volume (ball x r \ S))) ^ (1 - 1 / (d : ℝ))
      = 2 * (2⁻¹ * (min (volume (ball x r ∩ S)) (volume (ball x r \ S))) ^
          (1 - 1 / (d : ℝ))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * (ENNReal.ofReal C₂ * V) := by gcongr
    _ = ENNReal.ofReal (2 * C₂) * V := by
        rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]; norm_num

end

end AnalysisBase.BoundedVariation
