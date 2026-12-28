/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianQuadraticVariation

/-!
# A probability estimate for the Itô integral of a step process

Øksendal, *Stochastic Differential Equations*, defines in Section 3.3 the Itô integral of a
process `f` of the class `W(S, T)` (Definition 3.3.2) as the limit in probability (3.3.1) of the
integrals of step processes `f_n` with `∫_S^T (f_n - f)² dt → 0` in probability. That these
integrals converge in probability, and that the limit depends only on `f`, rest on this estimate
for a step process `∑_j a_j 1_{[τ_j, τ_{j+1})}`: for a real Brownian motion `B` for a filtration
`ℱ`, times `τ_0 ≤ τ_1 ≤ ⋯`, bounded random variables `a_j`, each `ℱ_{τ_j}`-measurable, `ε > 0`
and `δ ≥ 0`,
`P(|∑_j a_j ΔB_j| ≥ ε) ≤ P(∑_j a_j² Δτ_j > δ) + δ / ε²`.

The proof stops the step process, in discrete time, before its quadratic variation exceeds `δ`:
the coefficients `a'_j = a_j 1_{∑_{i ≤ j} a_i² Δτ_i ≤ δ}` are still bounded and
`ℱ_{τ_j}`-measurable, their quadratic variation `∑_j a'_j² Δτ_j` is at most `δ` everywhere, and
`∑_j a'_j ΔB_j = ∑_j a_j ΔB_j` wherever `∑_j a_j² Δτ_j ≤ δ`. By the orthogonality of the terms
`a'_j ΔB_j` (`AnalysisBase.Stochastic.integral_sq_sum_mul_of_indepFun`),
`E[(∑_j a'_j ΔB_j)²] = E[∑_j a'_j² Δτ_j] ≤ δ`, and Chebyshev's inequality bounds the
probability that `|∑_j a'_j ΔB_j| ≥ ε` by `δ / ε²`.

## Main results

* `AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le`: the estimate.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The stopped weights stay below `δ`: for `w_i ≥ 0` and `δ ≥ 0`,
`∑_{j<N} w_j 1_{∑_{i ≤ j} w_i ≤ δ} ≤ δ`. -/
private lemma sum_ite_partialSum_le {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : 0 ≤ δ)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, (if ∑ i ∈ Finset.range (j + 1), w i ≤ δ then w j else 0) ≤ δ := by
  induction N with
  | zero => simpa using hδ
  | succ N ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · have hle : ∑ j ∈ Finset.range N,
          (if ∑ i ∈ Finset.range (j + 1), w i ≤ δ then w j else 0) ≤
            ∑ j ∈ Finset.range N, w j :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp [hw j]
      rw [Finset.sum_range_succ] at h
      linarith
    · simpa using ih

/-- Chebyshev's inequality from a bound on the second moment: `P(|Y| ≥ ε) ≤ δ / ε²` when
`E[Y²] ≤ δ`. -/
private lemma measure_le_abs_le_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) {ε δ : ℝ}
    (hε : 0 < ε) (h : ∫ ω, Y ω ^ 2 ∂P ≤ δ) :
    P {ω | ε ≤ |Y ω|} ≤ ENNReal.ofReal (δ / ε ^ 2) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg (f := fun ω ↦ Y ω ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Y ω)) hY.integrable_sq (ε ^ 2)
  have hreal : P.real {ω | ε ^ 2 ≤ Y ω ^ 2} ≤ δ / ε ^ 2 := by
    rw [le_div_iff₀ hε2]
    exact (mul_comm _ _).le.trans (hm.trans h)
  calc P {ω | ε ≤ |Y ω|} ≤ P {ω | ε ^ 2 ≤ Y ω ^ 2} := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs _)
    _ = ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ Y ω ^ 2}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (δ / ε ^ 2) := ENNReal.ofReal_le_ofReal hreal

section Stopped

variable {Ω : Type*}

/-- The quadratic variation `∑_{i ≤ j} a_i(ω)² (τ_{i+1} - τ_i)` of a step process up to and
including its step `j`. -/
private noncomputable def stepQV (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i)

/-- The coefficients of a step process stopped before its quadratic variation exceeds `δ`:
`a_j 1_{∑_{i ≤ j} a_i² Δτ_i ≤ δ}`. -/
private noncomputable def stoppedCoeff (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (δ : ℝ) (j : ℕ) :
    Ω → ℝ :=
  {ω | stepQV τ a j ω ≤ δ}.indicator (a j)

end Stopped

/-- **A probability estimate for the Itô integral of a step process** (the estimate behind
Øksendal's (3.3.1)): for a real Brownian motion `B` for `ℱ`, times `τ_0 ≤ τ_1 ≤ ⋯`, random variables
`a_j` bounded by `M`, each `ℱ_{τ_j}`-measurable, `ε > 0` and `δ ≥ 0`,
`P(|∑_{j<N} a_j ΔB_j| ≥ ε) ≤ P(∑_{j<N} a_j² Δτ_j > δ) + δ / ε²`, where
`ΔB_j = B_{τ_{j+1}} - B_{τ_j}` and `Δτ_j = τ_{j+1} - τ_j`. -/
theorem measure_abs_sum_mul_inc_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {a : ℕ → Ω → ℝ}
    (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ} (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ε ≤ |∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω)|} ≤
      P {ω | δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)} +
        ENNReal.ofReal (δ / ε ^ 2) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : ∀ j, τ j ≤ τ (j + 1) := fun j ↦ hτ (Nat.le_succ j)
  have hΔ : ∀ j, 0 ≤ (τ (j + 1) : ℝ) - τ j := fun j ↦
    sub_nonneg.2 (NNReal.coe_le_coe.2 (hle j))
  have hw : ∀ ω i, 0 ≤ a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) := fun ω i ↦
    mul_nonneg (sq_nonneg _) (hΔ i)
  -- The stopped coefficients are adapted and bounded.
  have hSm : ∀ j, Measurable[ℱ (τ j)] (stepQV τ a j) := by
    intro j
    unfold stepQV
    refine Finset.measurable_sum _ fun i hi ↦ ?_
    have hij : τ i ≤ τ j := hτ (Nat.lt_add_one_iff.1 (Finset.mem_range.1 hi))
    exact (((ham i).mono (ℱ.mono hij) le_rfl).pow_const 2).mul_const _
  have hS : ∀ j, MeasurableSet[ℱ (τ j)] {ω | stepQV τ a j ω ≤ δ} := fun j ↦
    hSm j (measurableSet_Iic : MeasurableSet (Set.Iic δ))
  have ha'm : ∀ j, Measurable[ℱ (τ j)] (stoppedCoeff τ a δ j) := fun j ↦
    (ham j).indicator (hS j)
  have ha'b : ∀ j ω, |stoppedCoeff τ a δ j ω| ≤ M := by
    intro j ω
    simp only [stoppedCoeff, Set.indicator_apply]
    split_ifs
    · exact hab j ω
    · simpa using (abs_nonneg (a j ω)).trans (hab j ω)
  have ha'2 : ∀ j, Integrable (fun ω ↦ stoppedCoeff τ a δ j ω ^ 2) P := fun j ↦
    (MemLp.of_bound ((ha'm j).mono (ℱ.le _) le_rfl).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact ha'b j ω)).integrable_sq
  -- The quadratic variation of the stopped process is at most `δ`.
  have hpath : ∀ ω, ∑ j ∈ Finset.range N,
      stoppedCoeff τ a δ j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) ≤ δ := by
    intro ω
    calc ∑ j ∈ Finset.range N, stoppedCoeff τ a δ j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)
        = ∑ j ∈ Finset.range N,
            (if ∑ i ∈ Finset.range (j + 1), a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) ≤ δ
              then a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [stoppedCoeff, stepQV, Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs <;> simp
      _ ≤ δ := sum_ite_partialSum_le (w := fun i ↦ a i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i))
          (hw ω) hδ N
  -- Where the quadratic variation is at most `δ`, the stopped sum is the sum.
  have hsub : {ω | ε ≤ |∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω)|} ⊆
      {ω | δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)} ∪
        {ω | ε ≤ |∑ j ∈ Finset.range N,
          stoppedCoeff τ a δ j ω * (B (τ (j + 1)) ω - B (τ j) ω)|} := by
    intro ω hω
    by_cases h : δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)
    · exact Or.inl h
    · refine Or.inr ?_
      have heq : ∀ j ∈ Finset.range N, stoppedCoeff τ a δ j ω = a j ω := by
        intro j hj
        have hSj : stepQV τ a j ω ≤ δ :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Finset.mem_range.1 hj)) fun i _ _ ↦ hw ω i).trans
            (not_lt.1 h)
        simp only [stoppedCoeff, Set.indicator_apply, Set.mem_ofPred_eq, hSj, ↓reduceIte]
      have hsum : ∑ j ∈ Finset.range N,
          stoppedCoeff τ a δ j ω * (B (τ (j + 1)) ω - B (τ j) ω) =
            ∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [heq j hj]
      change ε ≤ |∑ j ∈ Finset.range N,
        stoppedCoeff τ a δ j ω * (B (τ (j + 1)) ω - B (τ j) ω)|
      rw [hsum]
      exact hω
  -- The second moment of the stopped sum is at most `δ`.
  have hXm : ∀ j, Measurable[ℱ (τ (j + 1))] fun ω ↦ B (τ (j + 1)) ω - B (τ j) ω := fun j ↦
    (hB.adapted _).sub ((hB.adapted _).mono (ℱ.mono (hle j)) le_rfl)
  have hX0 : ∀ j, ∫ ω, (B (τ (j + 1)) ω - B (τ j) ω) ∂P = 0 := fun j ↦ by
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _), hB.integral_eval,
      hB.integral_eval, sub_zero]
  have hXind : ∀ j (Z : Ω → ℝ), Measurable[ℱ (τ j)] Z →
      Z ⟂ᵢ[P] fun ω ↦ B (τ (j + 1)) ω - B (τ j) ω := fun j _ hZ ↦
    hB.indepFun_inc (hle j) hZ
  have hY2 : ∫ ω, (∑ j ∈ Finset.range N,
      stoppedCoeff τ a δ j ω * (B (τ (j + 1)) ω - B (τ j) ω)) ^ 2 ∂P ≤ δ := by
    rw [integral_sq_sum_mul_of_indepFun hτ ha'm ha'b hXm (fun j ↦ hB.memLp_inc _ _) hX0
      hXind N]
    calc ∑ j ∈ Finset.range N, (∫ ω, stoppedCoeff τ a δ j ω ^ 2 ∂P) *
          ∫ ω, (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 ∂P
        = ∑ j ∈ Finset.range N,
            ∫ ω, stoppedCoeff τ a δ j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hB.integral_inc_sq (hle j), integral_mul_const]
      _ = ∫ ω, ∑ j ∈ Finset.range N,
            stoppedCoeff τ a δ j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) ∂P :=
          (integral_finsetSum _ fun j _ ↦ (ha'2 j).mul_const ((τ (j + 1) : ℝ) - τ j)).symm
      _ ≤ ∫ _ω, δ ∂P := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (sq_nonneg _) (hΔ j))
          (integrable_const δ) (Filter.Eventually.of_forall hpath)
      _ = δ := by simp
  have hYm : MemLp (fun ω ↦ ∑ j ∈ Finset.range N,
      stoppedCoeff τ a δ j ω * (B (τ (j + 1)) ω - B (τ j) ω)) 2 P :=
    memLp_finsetSum _ fun j _ ↦
      (memLp_top_of_bound ((ha'm j).mono (ℱ.le _) le_rfl).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact ha'b j ω)).fun_mul (hB.memLp_inc _ _)
  calc P {ω | ε ≤ |∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω)|}
      ≤ P ({ω | δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)} ∪
          {ω | ε ≤ |∑ j ∈ Finset.range N,
            stoppedCoeff τ a δ j ω * (B (τ (j + 1)) ω - B (τ j) ω)|}) := measure_mono hsub
    _ ≤ P {ω | δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)} +
          P {ω | ε ≤ |∑ j ∈ Finset.range N,
            stoppedCoeff τ a δ j ω * (B (τ (j + 1)) ω - B (τ j) ω)|} := measure_union_le _ _
    _ ≤ P {ω | δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)} +
          ENNReal.ofReal (δ / ε ^ 2) :=
        add_le_add le_rfl (measure_le_abs_le_of_integral_sq_le hYm hε hY2)

end AnalysisBase.Stochastic
