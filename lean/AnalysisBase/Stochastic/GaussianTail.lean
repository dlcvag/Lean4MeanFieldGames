/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Bounds on the tail of a centred Gaussian

For a centred Gaussian of variance `v > 0` and a level `a > 0` with `v ≤ a²`, the tail
`P[X ≥ a]` is at least `(v / a) (2 π v)^{-1/2} e^{-3/2} e^{-a² / (2 v)}`: on `[a, a + v / a]` the
density is at least `(2 π v)^{-1/2} e^{-(a² + 3 v) / (2 v)}`, since `(a + v / a)² ≤ a² + 3 v`.
Chernoff's bound gives `P[X ≥ a] ≤ e^{-a² / (2 v)}` for `a ≥ 0`. Together they say that the tail
is `e^{-a² / (2 v)}` up to a factor of order `√v / a`, which is what the lower half of the law of
the iterated logarithm (Øksendal, *Stochastic Differential Equations*, Theorem 5.1.2) needs.

## Main results

* `AnalysisBase.Stochastic.gaussianReal_Ici_ge`: the lower bound for `gaussianReal 0 v`.
* `AnalysisBase.Stochastic.measure_ge_ge_of_hasLaw_gaussianReal`: the lower bound for a random
  variable with law `gaussianReal 0 v`.
* `AnalysisBase.Stochastic.measureReal_ge_le_of_hasLaw_gaussianReal`: Chernoff's upper bound.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **A lower bound for the Gaussian tail**: for `v > 0` and `a > 0` with `v ≤ a²`,
`gaussianReal 0 v [a, ∞) ≥ (v / a) (2 π v)^{-1/2} e^{-(3/2 + a² / (2 v))}`. -/
theorem gaussianReal_Ici_ge {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 < a) (hav : (v : ℝ) ≤ a ^ 2) :
    ENNReal.ofReal ((v : ℝ) / a * ((√(2 * π * v))⁻¹ * rexp (-(3 / 2 + a ^ 2 / (2 * v))))) ≤
      gaussianReal 0 v (Set.Ici a) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hm0 : 0 ≤ (√(2 * π * v))⁻¹ * rexp (-(3 / 2 + a ^ 2 / (2 * v))) := by positivity
  rw [gaussianReal_apply 0 hv]
  calc ENNReal.ofReal ((v : ℝ) / a * ((√(2 * π * v))⁻¹ * rexp (-(3 / 2 + a ^ 2 / (2 * v)))))
      = ∫⁻ _ in Set.Icc a (a + v / a),
          ENNReal.ofReal ((√(2 * π * v))⁻¹ * rexp (-(3 / 2 + a ^ 2 / (2 * v)))) := by
        rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left,
          ← ENNReal.ofReal_mul hm0, mul_comm]
    _ ≤ ∫⁻ x in Set.Icc a (a + v / a), gaussianPDF 0 v x := by
        refine setLIntegral_mono (measurable_gaussianPDF 0 v) fun x hx ↦ ?_
        rw [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.exp_le_exp, sub_zero]
        -- `x² ≤ (a + v / a)² ≤ a² + 3 v`
        have hx0 : 0 ≤ x := ha.le.trans hx.1
        have hsq : x ^ 2 ≤ (a + v / a) ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
        have hva : ((v : ℝ) / a) ^ 2 ≤ v := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          nlinarith
        have h3 : x ^ 2 ≤ a ^ 2 + 3 * v := by
          have : (a + v / a) ^ 2 = a ^ 2 + 2 * v + ((v : ℝ) / a) ^ 2 := by
            field_simp
            ring
          linarith
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
        have : (3 / 2 + a ^ 2 / (2 * v)) * (2 * v) = 3 * v + a ^ 2 := by
          field_simp
        linarith
    _ ≤ ∫⁻ x in Set.Ici a, gaussianPDF 0 v x := lintegral_mono_set Set.Icc_subset_Ici_self

/-- **A lower bound for the Gaussian tail of a random variable**: if `X` has law `gaussianReal 0 v`
with `v > 0`, and `a > 0` with `v ≤ a²`, then
`P[X ≥ a] ≥ (v / a) (2 π v)^{-1/2} e^{-(3/2 + a² / (2 v))}`. -/
theorem measure_ge_ge_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0)
    {a : ℝ} (ha : 0 < a) (hav : (v : ℝ) ≤ a ^ 2) :
    ENNReal.ofReal ((v : ℝ) / a * ((√(2 * π * v))⁻¹ * rexp (-(3 / 2 + a ^ 2 / (2 * v))))) ≤
      P {ω | a ≤ X ω} := by
  refine (gaussianReal_Ici_ge hv ha hav).trans_eq ?_
  rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici]
  rfl

/-- **Chernoff's bound for a centred Gaussian**: if `X` has law `gaussianReal 0 v` with `v > 0`
and `a ≥ 0`, then `P[X ≥ a] ≤ e^{-a² / (2 v)}`. -/
theorem measureReal_ge_le_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ X ω} ≤ rexp (-(a ^ 2 / (2 * v))) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hint : Integrable (fun ω ↦ rexp (a / v * X ω)) P := by
    rw [← mgf_pos_iff, mgf_gaussianReal hX]
    exact Real.exp_pos _
  refine (measure_ge_le_exp_mul_mgf a (by positivity) hint).trans_eq ?_
  rw [mgf_gaussianReal hX, ← Real.exp_add]
  congr 1
  field_simp
  ring

end AnalysisBase.Stochastic
