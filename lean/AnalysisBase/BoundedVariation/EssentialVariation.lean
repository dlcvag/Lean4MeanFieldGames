/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.LebesgueBesicovitch

/-!
# Essential variation of a function of one variable

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Section 5.10.1,
Definition 5.11 and Theorem 5.21 (p. 245). Statements are in
`docs/proposals/EG-FINE-PROPERTIES-1.md`.

## Main definitions

* `AnalysisBase.BoundedVariation.ApproxContinuousAtReal f t`: `f : ℝ → ℝ` is approximately
  continuous at `t` (Evans–Gariepy Definition 1.29, for `n = m = 1`; the densities are taken over
  the closed balls `[t - r, t + r]`, as in `AnalysisBase.Spec.Lp.Approximate`).
* `AnalysisBase.BoundedVariation.essVariation f a b`: the essential variation of `f` on `(a, b)`
  (Definition 5.11), the supremum of `∑ |f (t (j+1)) - f (t j)|` over the finite partitions
  `t 1 < ⋯ < t (m+1)` of `(a, b)` into points of approximate continuity of `f`. It is the
  variation `eVariationOn` of `f` on the set of points of `(a, b)` of approximate continuity:
  `eVariationOn` is the supremum over finite monotone sequences in the set, and repeated points
  contribute zero.
* `AnalysisBase.BoundedVariation.testVariation f a b`: the variation measure `‖Df‖(a, b)` of an
  interval as the book defines it (Section 5.1), `sup { ∫ f φ' | φ ∈ C¹_c(a, b), |φ| ≤ 1 }`.

## Main results

* `AnalysisBase.BoundedVariation.ae_approxContinuousAtReal`: a measurable function is
  approximately continuous almost everywhere.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- **Approximate continuity** of `f : ℝ → ℝ` at `t` (Evans–Gariepy, Definition 1.29, p. 58):
for every `ε > 0` the density of `{y | ε ≤ |f y - f t|}` in `[t - r, t + r]` tends to `0` as
`r → 0⁺`. -/
def ApproxContinuousAtReal (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ =>
    volume (closedBall t r ∩ {y | ε ≤ |f y - f t|}) / volume (closedBall t r)) (𝓝[>] 0) (𝓝 0)

/-- **Essential variation** of `f` on the interval `(a, b)` (Evans–Gariepy, Definition 5.11,
p. 245): the supremum of `∑ⱼ |f (tⱼ₊₁) - f (tⱼ)|` over all finite partitions
`a < t₁ < ⋯ < tₘ₊₁ < b` all of whose points are points of approximate continuity of `f`. -/
def essVariation (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn f (Ioo a b ∩ {t | ApproxContinuousAtReal f t})

/-- **The variation `‖Df‖(a, b)`** of `f` on the interval `(a, b)` (Evans–Gariepy, Section 5.1):
`sup { ∫_a^b f φ' dx | φ ∈ C¹_c(a, b), |φ| ≤ 1 }`. -/
def testVariation (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ φ : {φ : ℝ → ℝ // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b ∧
      ∀ x, |φ x| ≤ 1}, ENNReal.ofReal (∫ x in Ioo a b, f x * deriv φ.1 x)

/-- A function which is locally integrable on `ℝ` is approximately continuous almost
everywhere (Evans–Gariepy, Theorem 1.37, p. 58, here for locally integrable functions of one
variable): the Lebesgue points are points of approximate continuity. -/
theorem ae_approxContinuousAtReal {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ t, ApproxContinuousAtReal f t := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub hf]
    with t ht
  have ht' : Tendsto (fun r : ℝ => ⨍ y in closedBall t r, ‖f y - f t‖) (𝓝[>] 0) (𝓝 0) :=
    ht.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) t)
  intro ε hε
  have hbound : ∀ r : ℝ, 0 < r →
      volume (closedBall t r ∩ {y | ε ≤ |f y - f t|}) / volume (closedBall t r) ≤
        ENNReal.ofReal ((⨍ y in closedBall t r, ‖f y - f t‖) / ε) := by
    intro r hr
    have hBpos : 0 < volume.real (closedBall t r) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume t hr).ne' measure_closedBall_lt_top.ne
    have hint : IntegrableOn (fun y => ‖f y - f t‖) (closedBall t r) volume :=
      ((hf.integrableOn_isCompact (isCompact_closedBall t r)).sub
        (integrableOn_const (isCompact_closedBall t r).measure_lt_top.ne)).norm
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (closedBall t r))
      (f := fun y => ‖f y - f t‖) (Eventually.of_forall fun y => norm_nonneg _) hint ε
    have hS : (volume.restrict (closedBall t r)).real {y | ε ≤ ‖f y - f t‖} =
        volume.real (closedBall t r ∩ {y | ε ≤ |f y - f t|}) := by
      simp only [Measure.real, Measure.restrict_apply' measurableSet_closedBall, Real.norm_eq_abs,
        Set.inter_comm]
    rw [hS] at hmk
    have hSfin : volume (closedBall t r ∩ {y | ε ≤ |f y - f t|}) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_left)
    have hratio : volume (closedBall t r ∩ {y | ε ≤ |f y - f t|}) / volume (closedBall t r) =
        ENNReal.ofReal (volume.real (closedBall t r ∩ {y | ε ≤ |f y - f t|}) /
          volume.real (closedBall t r)) := by
      rw [ENNReal.ofReal_div_of_pos hBpos, measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal hSfin, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
    rw [hratio]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [setAverage_eq, smul_eq_mul, div_le_div_iff₀ hBpos hε]
    have hcancel : (volume.real (closedBall t r))⁻¹ * (∫ x in closedBall t r, ‖f x - f t‖) *
        volume.real (closedBall t r) = ∫ x in closedBall t r, ‖f x - f t‖ := by
      field_simp
    rw [hcancel]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => bot_le)
    (by filter_upwards [self_mem_nhdsWithin] with r hr using hbound r hr)
  simpa using ENNReal.tendsto_ofReal (ht'.div_const ε)

end

end AnalysisBase.BoundedVariation
