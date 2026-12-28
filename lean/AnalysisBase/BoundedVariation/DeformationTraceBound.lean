/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceVectorTrace

/-! # The bound (1.15) in a Lipschitz chart

Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1, the bound (1.15)
from the estimate (1.19) of Lemma 1.1. In a Lipschitz chart `c`, let `U` have symmetric gradient
`ε` on `chartRegion c` and vanish off a ball, and let `γ` be its vector trace. Then
`∫ |γ| dy ≤ K (∫_{chartRegion c} |U| + ∑ᵢⱼ |εᵢⱼ|(ℝ^{n+1}))`, where `K` depends on the chart only.
The proof applies the estimate (1.19) with `δ = 1` to the trace of `⟨α, U⟩` along each of the
`n + 1` directions `α` of `dirBasis`, reads it in the graph variable (the weight `α₀ - Da α'` is
bounded below by the transversality margin), and recovers `γ` from the `n + 1` pairings.

* `strainMass ε`: `∑ᵢⱼ |εᵢⱼ|(ℝ^d)`.
* `variation_directionalMeasure_le`: `|αᵀ ε α|(ℝ^d) ≤ |α|² ∑ᵢⱼ |εᵢⱼ|(ℝ^d)`.
* `norm_le_sum_dirBasis`: a vector is bounded by its pairings with the chart directions.
* `HasBDDerivative.integral_norm_chartTrace_le`: the bound in a chart.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

section Mass

variable {d : ℕ}

/-- The total mass `∑ᵢⱼ |εᵢⱼ|(ℝ^d)` of a family of signed measures. -/
def strainMass (ε : Fin d → Fin d → SignedMeasure (E d)) : ℝ :=
  ∑ i, ∑ j, ((ε i j).variation univ).toReal

theorem strainMass_nonneg (ε : Fin d → Fin d → SignedMeasure (E d)) : 0 ≤ strainMass ε :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- **The mass of a directional measure.** `|αᵀ ε α|(ℝ^d) ≤ |α|² ∑ᵢⱼ |εᵢⱼ|(ℝ^d)`. -/
theorem variation_directionalMeasure_le (ε : Fin d → Fin d → SignedMeasure (E d)) (v : E d) :
    ((directionalMeasure ε v).variation univ).toReal ≤ ‖v‖ ^ 2 * strainMass ε := by
  have hfin : ∀ i j, (ε i j).variation univ ≠ ⊤ := fun i j => by
    have := isFiniteMeasure_variation_signed (ε i j)
    exact measure_ne_top _ _
  have h1 : (directionalMeasure ε v).variation ≤
      ∑ i, ∑ j, ‖v i * v j‖₊ • (ε i j).variation := by
    unfold directionalMeasure
    refine (VectorMeasure.variation_finsetSum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (VectorMeasure.variation_finsetSum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [VectorMeasure.variation_smul]
  have h2 : (directionalMeasure ε v).variation univ ≤
      ∑ i, ∑ j, ((‖v i * v j‖₊ : ℝ≥0∞) * (ε i j).variation univ) := by
    refine (Measure.le_iff'.1 h1 univ).trans ?_
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply]
    simp [ENNReal.smul_def]
  have h3 : ((directionalMeasure ε v).variation univ).toReal ≤
      ∑ i, ∑ j, |v i * v j| * ((ε i j).variation univ).toReal := by
    refine (ENNReal.toReal_mono ?_ h2).trans ?_
    · exact ne_of_lt (ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ =>
        ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (hfin i j)))
    · rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.2 fun j _ =>
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin i j))]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [ENNReal.toReal_sum (fun j _ =>
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin i j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]
  refine h3.trans ?_
  unfold strainMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hi : |v i| ≤ ‖v‖ := by
    simpa using PiLp.norm_apply_le v i
  have hj : |v j| ≤ ‖v‖ := by
    simpa using PiLp.norm_apply_le v j
  have : |v i * v j| ≤ ‖v‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right this ENNReal.toReal_nonneg

end Mass

section Directions

variable {n : ℕ}

theorem dirCoef_dirBasis (c : LipschitzChart n) (m k : Option (Fin n)) :
    dirCoef c m (dirBasis c k) = if m = k then 1 else 0 := by
  have hρ := (dirRadius_pos c).ne'
  cases m <;> cases k <;>
    simp [dirCoef, dirBasis, hρ]

theorem inner_chartVec_dirDual (c : LipschitzChart n) (k m : Option (Fin n)) :
    ⟪chartVec c (dirBasis c k), chartVec c (dirDual c m)⟫ = if m = k then 1 else 0 := by
  rw [chartVec_inner_chartVec, dirDual_inner, dirCoef_dirBasis]

/-- A vector is the combination of the dual vectors with its pairings with the directions. -/
theorem eq_sum_inner_dirBasis (c : LipschitzChart n) (v : E (n + 1)) :
    v = ∑ m, ⟪chartVec c (dirBasis c m), v⟫ • chartVec c (dirDual c m) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_dirBasis c fun k => ?_
  rw [inner_sub_right, inner_sum]
  simp only [inner_smul_right, inner_chartVec_dirDual, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

/-- **A vector is bounded by its pairings with the chart directions.** -/
theorem norm_le_sum_dirBasis (c : LipschitzChart n) (v : E (n + 1)) :
    ‖v‖ ≤ ∑ m, |⟪chartVec c (dirBasis c m), v⟫| * ‖chartVec c (dirDual c m)‖ := by
  conv_lhs => rw [eq_sum_inner_dirBasis c v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

end Directions

section Chart

variable {n : ℕ} {c : LipschitzChart n} {U : E (n + 1) → E (n + 1)}
  {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}

/-- The transversality margin `α₀ - C ‖α'‖` of the `m`-th chart direction. -/
def dirMargin (c : LipschitzChart n) (m : Option (Fin n)) : ℝ :=
  (dirBasis c m).1 - c.lip * ‖(dirBasis c m).2‖

theorem dirMargin_pos (c : LipschitzChart n) (m : Option (Fin n)) : 0 < dirMargin c m := by
  have h := dirBasis_adm c m
  have := transversal_norm_lt (C := c.lip) (α := dirBasis c m) h.1 h.2
  unfold dirMargin
  linarith

/-- The constant of the bound along the `m`-th chart direction. -/
def dirConst (c : LipschitzChart n) (m : Option (Fin n)) : ℝ :=
  (dirBasis c m).1 / dirMargin c m *
    (traceConst * ‖chartVec c (dirBasis c m)‖ +
      (dirBasis c m).1⁻¹ * ‖chartVec c (dirBasis c m)‖ ^ 2)

theorem dirConst_nonneg (c : LipschitzChart n) (m : Option (Fin n)) : 0 ≤ dirConst c m := by
  have h := dirBasis_adm c m
  have := dirMargin_pos c m
  unfold dirConst
  have := traceConst_nonneg
  have : 0 < (dirBasis c m).1 := h.1
  positivity

/-- **The bound (1.19) along one chart direction, in the graph variable.** -/
theorem HasBDDerivative.integral_abs_inner_chartTrace_le
    (hε : HasBDDerivative (chartRegion c) U ε) (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0)
    {γ : E n → E (n + 1)} (hγ : IsChartTrace c hε hU0 γ) (m : Option (Fin n)) :
    ∫ y, |⟪chartVec c (dirBasis c m), γ y⟫| ≤
      dirConst c m * ((∫ x in chartRegion c, ‖U x‖) + strainMass ε) := by
  have hadm := dirBasis_adm c m
  set α := dirBasis c m with hαdef
  set w := chartVec c α with hw
  have h := hε.traceDataDir' hU0 hadm.1 hadm.2
  obtain ⟨g, hg⟩ := h.exists_trace
  have hmarg := dirMargin_pos c m
  -- step 1: the trace in the graph variable
  have hĝi : Integrable (graphTrace c.graph α g) := h.integrable_graphTrace' hg
  have hĝw := h.integrable_graphTrace hg
  have hae := hγ α hadm.1 hadm.2 g hg
  have e1 : ∫ y, |⟪w, γ y⟫| = ∫ y, |graphTrace c.graph α g y| :=
    integral_congr_ae (by filter_upwards [hae] with y hy; rw [← hy])
  have hw1 : ∀ y, dirMargin c m ≤ graphWeight c.graph α y := fun y =>
    graphWeight_ge (C := c.lip) (α := α) c.lipschitz y
  have e2 : α.1 * ∫ y, |g y| = ∫ y, |graphTrace c.graph α g y| * graphWeight c.graph α y :=
    h.integral_abs_graphTrace g
  have hwi : Integrable fun y => |graphTrace c.graph α g y| * graphWeight c.graph α y := by
    refine hĝw.norm.congr (Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (lt_of_lt_of_le hmarg (hw1 y))]
  have e3 : dirMargin c m * ∫ y, |graphTrace c.graph α g y| ≤
      α.1 * ∫ y, |g y| := by
    rw [e2, ← integral_const_mul]
    refine integral_mono (hĝi.abs.const_mul _) hwi fun y => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hw1 y) (abs_nonneg _)
  -- step 2: the estimate (1.19) with `δ = 1`
  have e4 := h.integral_trace_le hg zero_lt_one
  rw [div_one] at e4
  -- step 3: the two terms
  set I := ∫ x in chartRegion c, ‖U x‖ with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg (isOpen_chartRegion c).measurableSet fun _ _ =>
    norm_nonneg _
  have hM0 := strainMass_nonneg ε
  have e5 : ∫ p, |chartScalar c U α p| ≤ ‖w‖ * I := by
    set G : E (n + 1) → ℝ := (chartRegion c).indicator fun x => ‖U x‖ with hG
    have hGi : Integrable G := by
      rw [hG, integrable_indicator_iff (isOpen_chartRegion c).measurableSet]
      exact hε.1.norm
    have hmp := measurePreserving_chartEquiv c
    have hGe : Integrable fun p => G (chartEquiv c p) :=
      (hmp.integrable_comp_emb (chartEquiv c).measurableEmbedding).2 hGi
    have hpt : ∀ p, |chartScalar c U α p| ≤ ‖w‖ * G (chartEquiv c p) := by
      intro p
      unfold chartScalar
      by_cases hp : p ∈ aboveGraph c.graph
      · have hp' : chartEquiv c p ∈ chartRegion c := by
          rw [← mem_preimage, chartEquiv_preimage_chartRegion]; exact hp
        rw [indicator_of_mem hp, hG, indicator_of_mem hp']
        exact (abs_real_inner_le_norm _ _)
      · rw [indicator_of_notMem hp]
        have hp' : chartEquiv c p ∉ chartRegion c := by
          rw [← mem_preimage, chartEquiv_preimage_chartRegion]; exact hp
        rw [hG, indicator_of_notMem hp']
        simp
    calc ∫ p, |chartScalar c U α p| ≤ ∫ p, ‖w‖ * G (chartEquiv c p) :=
          integral_mono h.integrable.abs (hGe.const_mul _) hpt
      _ = ‖w‖ * ∫ x, G x := by
          rw [integral_const_mul, hmp.integral_comp' G]
      _ = ‖w‖ * I := by
          rw [hG, integral_indicator (isOpen_chartRegion c).measurableSet]
  have e6 : (α.1⁻¹ * (chartMeasure c ε α).variation.real
      (tilt (dirSlope α) ⁻¹' aboveStrip h.graph 1)) ≤ α.1⁻¹ * (‖w‖ ^ 2 * strainMass ε) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hadm.1.le)
    have := isFiniteMeasure_variation_signed (chartMeasure c ε α)
    refine (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans ?_
    have h1 : (chartMeasure c ε α).variation univ ≤ (directionalMeasure ε w).variation univ := by
      refine (Measure.le_iff'.1 VectorMeasure.variation_map_le univ).trans ?_
      rw [Measure.map_apply (chartEquiv c).symm.measurable MeasurableSet.univ, preimage_univ]
    have h2 := variation_directionalMeasure_le ε w
    have := isFiniteMeasure_variation_signed (directionalMeasure ε w)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans h2
  -- assembly
  have e7 : ∫ y, |g y| ≤ traceConst * (‖w‖ * I) + α.1⁻¹ * (‖w‖ ^ 2 * strainMass ε) := by
    refine e4.trans (add_le_add ?_ e6)
    exact mul_le_mul_of_nonneg_left e5 traceConst_nonneg
  rw [e1]
  have hα0 : 0 < α.1 := hadm.1
  have e8 : ∫ y, |graphTrace c.graph α g y| ≤
      α.1 / dirMargin c m * ∫ y, |g y| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hmarg]
    linarith
  refine e8.trans ?_
  unfold dirConst
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hα0.le hmarg.le)
  refine e7.trans ?_
  have hw0 := norm_nonneg w
  have hinv : 0 ≤ α.1⁻¹ := inv_nonneg.2 hα0.le
  have := traceConst_nonneg
  nlinarith [mul_nonneg this hw0, mul_nonneg hinv (sq_nonneg ‖w‖), mul_nonneg hI0 hM0,
    mul_nonneg (mul_nonneg this hw0) hM0, mul_nonneg (mul_nonneg hinv (sq_nonneg ‖w‖)) hI0]

/-- The constant of the bound in the chart `c`. -/
def chartBoundConst (c : LipschitzChart n) : ℝ :=
  ∑ m, dirConst c m * ‖chartVec c (dirDual c m)‖

theorem chartBoundConst_nonneg (c : LipschitzChart n) : 0 ≤ chartBoundConst c :=
  Finset.sum_nonneg fun m _ => mul_nonneg (dirConst_nonneg c m) (norm_nonneg _)

/-- **The bound (1.15) in a Lipschitz chart.** The `L¹` norm of the vector trace is bounded by
`K (∫_{chartRegion c} |U| + ∑ᵢⱼ |εᵢⱼ|)`, with `K` depending on the chart only. -/
theorem HasBDDerivative.integral_norm_chartTrace_le
    (hε : HasBDDerivative (chartRegion c) U ε) (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0)
    {γ : E n → E (n + 1)} (hγi : Integrable γ) (hγ : IsChartTrace c hε hU0 γ) :
    ∫ y, ‖γ y‖ ≤ chartBoundConst c * ((∫ x in chartRegion c, ‖U x‖) + strainMass ε) := by
  set R := (∫ x in chartRegion c, ‖U x‖) + strainMass ε with hR
  have hint : ∀ m, Integrable fun y => |⟪chartVec c (dirBasis c m), γ y⟫| := fun m =>
    (((innerSL ℝ (chartVec c (dirBasis c m))).integrable_comp hγi)).abs
  calc ∫ y, ‖γ y‖ ≤ ∫ y, ∑ m, |⟪chartVec c (dirBasis c m), γ y⟫| * ‖chartVec c (dirDual c m)‖ :=
        integral_mono hγi.norm (integrable_finsetSum _ fun m _ => (hint m).mul_const _)
          fun y => norm_le_sum_dirBasis c (γ y)
    _ = ∑ m, (∫ y, |⟪chartVec c (dirBasis c m), γ y⟫|) * ‖chartVec c (dirDual c m)‖ := by
        rw [integral_finsetSum _ fun m _ => (hint m).mul_const _]
        exact Finset.sum_congr rfl fun m _ => integral_mul_const _ _
    _ ≤ ∑ m, (dirConst c m * R) * ‖chartVec c (dirDual c m)‖ :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
          (hε.integral_abs_inner_chartTrace_le hU0 hγ m) (norm_nonneg _)
    _ = chartBoundConst c * R := by
        unfold chartBoundConst
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring

end Chart

end

end AnalysisBase.BoundedVariation
