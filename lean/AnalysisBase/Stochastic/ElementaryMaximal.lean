/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianQuadraticVariation
import AnalysisBase.Stochastic.DoobMaximal
import AnalysisBase.Stochastic.ElementaryIntegralProcess
import AnalysisBase.Stochastic.ElementaryPartition

/-!
# A maximal estimate in probability for the indefinite integral of an elementary process

Øksendal, *Stochastic Differential Equations*, Section 3.3, p. 35, extends the Itô integral to
the class `W` and states that "as before there exists a t-continuous version" of it. For an
integrand of `W` the integrals `∫_0^T φ² dt` of the approximating elementary processes are only
small in probability, so the `L²` form of Doob's inequality used for the class `V` (Theorem
3.2.5) is replaced by an estimate in probability: for a real Brownian motion `B` for `ℱ` with
almost surely continuous paths, an elementary process `ψ` on `[S, T]`, `ε > 0` and `δ ≥ 0`,
`P(sup_{t ∈ [0, T]} |∫_0^t ψ dB| ≥ ε) ≤ P(∫_S^T ψ² dt > δ) + δ / ε²`.

The proof refines `ψ` to a step process `∑_j Y_j 1_{[τ_j, τ_{j+1})}` on one partition
(`exists_partition_of_elementary`), and stops it in discrete time before its quadratic variation
exceeds `δ`, as `AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le` does at the final time:
the coefficients `Y'_j = Y_j 1_{∑_{i ≤ j} Y_i² Δτ_i ≤ δ}` are still bounded and
`ℱ_{τ_j}`-measurable. The indefinite integral of the stopped process is a sum of indefinite
integrals of generators, so it is a martingale with continuous paths where `B`'s are; its second
moment at `T` is `E[∑_j Y'_j² Δτ_j] ≤ δ`, so Doob's inequality bounds the probability that its
supremum on `[0, T]` reaches `ε` by `δ / ε²`. Where `∫_S^T ψ² dt ≤ δ` the stopped process is the
process, at every time.

## Main results

* `AnalysisBase.Stochastic.elementaryIntegralProcess_sub`: the indefinite integral of a
  difference of elementary processes is the difference of their indefinite integrals.
* `AnalysisBase.Stochastic.measure_sup_elementaryIntegralProcess_ge_le`: the maximal estimate.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The indefinite integral of a difference of elementary processes is the difference of their
indefinite integrals. -/
theorem elementaryIntegralProcess_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (B : ℝ≥0 → Ω → ℝ) (φ ψ : ElementaryGen ℱ S T →₀ ℝ)
    (t : ℝ≥0) (ω : Ω) :
    elementaryIntegralProcess B (φ - ψ) t ω =
      elementaryIntegralProcess B φ t ω - elementaryIntegralProcess B ψ t ω := by
  unfold elementaryIntegralProcess
  exact Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _

/-- The stopped weights stay below `δ`: for `w_i ≥ 0` and `δ ≥ 0`,
`∑_{j<N} w_j 1_{∑_{i ≤ j} w_i ≤ δ} ≤ δ`. -/
private lemma sum_stopped_weights_le {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : 0 ≤ δ)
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

/-- **A maximal estimate in probability for the indefinite integral of an elementary process**
(the estimate behind Øksendal, Section 3.3, p. 35, "as before there exists a t-continuous
version"): for a real Brownian motion `B` for `ℱ` with almost surely continuous paths, an
elementary process `ψ` on `[S, T]`, `ε > 0` and `δ ≥ 0`,
`P(sup_{t ∈ [0, T]} |∫_0^t ψ dB| ≥ ε) ≤ P(∫_S^T ψ² dt > δ) + δ / ε²`. -/
theorem measure_sup_elementaryIntegralProcess_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {S T : ℝ≥0} (hST : S ≤ T) (ψ : ElementaryGen ℱ S T →₀ ℝ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖elementaryIntegralProcess B ψ t ω‖ₑ} ≤
      P {ω | ENNReal.ofReal δ < ∫⁻ t, ENNReal.ofReal ((ψ.sum fun g c ↦ c * g.process t ω) ^ 2)
        ∂(timeVolume S T)} + ENNReal.ofReal (δ / ε ^ 2) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨N, τ, Y, hτ, hτST, hYm, ⟨M, hM⟩, hproc, hint⟩ := exists_partition_of_elementary hST ψ
  have hle : ∀ j, τ j ≤ τ (j + 1) := fun j ↦ hτ (Nat.le_succ j)
  have hΔ : ∀ j, 0 ≤ (τ (j + 1) : ℝ) - τ j := fun j ↦
    sub_nonneg.2 (NNReal.coe_le_coe.2 (hle j))
  have hw : ∀ ω i, 0 ≤ Y i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) := fun ω i ↦
    mul_nonneg (sq_nonneg _) (hΔ i)
  -- The indefinite integral and the quadratic variation on the partition.
  have hI : ∀ t ω, elementaryIntegralProcess B ψ t ω =
      ∑ j ∈ Finset.range N, Y j ω * (B (min (τ (j + 1)) t) ω - B (min (τ j) t) ω) :=
    fun t ω ↦ hint (fun s ω ↦ B (min s t) ω) ω
  have hQV : ∀ ω, ∫⁻ t, ENNReal.ofReal ((ψ.sum fun g c ↦ c * g.process t ω) ^ 2)
      ∂(timeVolume S T) =
        ENNReal.ofReal (∑ j ∈ Finset.range N, Y j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)) := by
    intro ω
    simp only [hproc]
    exact lintegral_sq_step hτ hτST (fun j ↦ Y j ω) N
  -- The coefficients stopped before the quadratic variation exceeds `δ`.
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Ω → ℝ, ∀ j ω,
      Q j ω = ∑ i ∈ Finset.range (j + 1), Y i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hQm : ∀ j, Measurable[ℱ (τ j)] (Q j) := by
    intro j
    rw [show Q j = fun ω ↦ ∑ i ∈ Finset.range (j + 1), Y i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) from
      funext (hQ j)]
    refine Finset.measurable_sum _ fun i hi ↦ ?_
    have hij : τ i ≤ τ j := hτ (Nat.lt_add_one_iff.1 (Finset.mem_range.1 hi))
    exact (((hYm i).mono (ℱ.mono hij) le_rfl).pow_const 2).mul_const _
  have hS : ∀ j, MeasurableSet[ℱ (τ j)] {ω | Q j ω ≤ δ} := fun j ↦
    hQm j (measurableSet_Iic : MeasurableSet (Set.Iic δ))
  obtain ⟨Y', hY'⟩ : ∃ Y' : ℕ → Ω → ℝ, ∀ j, Y' j = {ω | Q j ω ≤ δ}.indicator (Y j) :=
    ⟨_, fun _ ↦ rfl⟩
  have hY'm : ∀ j, Measurable[ℱ (τ j)] (Y' j) := fun j ↦ by
    rw [hY' j]
    exact (hYm j).indicator (hS j)
  have hY'b : ∀ j ω, |Y' j ω| ≤ M := by
    intro j ω
    rw [hY' j]
    by_cases h : ω ∈ {ω | Q j ω ≤ δ}
    · rw [Set.indicator_of_mem h]
      exact hM j ω
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact (abs_nonneg _).trans (hM j ω)
  -- The indefinite integral of the stopped process, a sum of those of generators.
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ElementaryGen ℱ S T, ∀ j t ω,
      (g j).integralProcess B t ω = Y' j ω * (B (min (τ (j + 1)) t) ω - B (min (τ j) t) ω) :=
    ⟨fun j ↦
      { a := τ j, b := τ (j + 1), e := Y' j, le_a := (hτST j).1, a_le_b := hle j,
        b_le := (hτST (j + 1)).2, measurable_e := hY'm j, bounded_e := ⟨M, hY'b j⟩ },
      fun _ _ _ ↦ rfl⟩
  obtain ⟨I', hI'⟩ : ∃ I' : ℝ≥0 → Ω → ℝ,
      I' = ∑ j ∈ Finset.range N, (g j).integralProcess B := ⟨_, rfl⟩
  have hI'apply : ∀ t ω, I' t ω =
      ∑ j ∈ Finset.range N, Y' j ω * (B (min (τ (j + 1)) t) ω - B (min (τ j) t) ω) := by
    intro t ω
    rw [hI', Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hg j t ω
  have hmart : Martingale I' ℱ P := by
    rw [hI']
    exact Finset.sum_induction _ (fun X ↦ Martingale X ℱ P) (fun _ _ h1 h2 ↦ h1.add h2)
      (martingale_zero ℝ ℱ P) fun j _ ↦ (g j).martingale_integralProcess hB
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I' t ω := by
    filter_upwards [hBc] with ω hω
    have h : (fun t ↦ I' t ω) = fun t ↦ ∑ j ∈ Finset.range N, (g j).integralProcess B t ω := by
      funext t
      rw [hI', Finset.sum_apply, Finset.sum_apply]
    rw [h]
    exact continuous_finsetSum _ fun j _ ↦ (g j).continuous_integralProcess hω
  -- At time `T`, the stopped process is a sum over the partition.
  have hI'T : ∀ ω, I' T ω = ∑ j ∈ Finset.range N, Y' j ω * (B (τ (j + 1)) ω - B (τ j) ω) := by
    intro ω
    rw [hI'apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [min_eq_left (hτST (j + 1)).2, min_eq_left (hτST j).2]
  -- The quadratic variation of the stopped process is at most `δ`.
  have hpath : ∀ ω, ∑ j ∈ Finset.range N, Y' j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) ≤ δ := by
    intro ω
    calc ∑ j ∈ Finset.range N, Y' j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)
        = ∑ j ∈ Finset.range N,
            (if ∑ i ∈ Finset.range (j + 1), Y i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i) ≤ δ
              then Y j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hQ j ω, hY' j]
          by_cases h : Q j ω ≤ δ
          · have hmem : ω ∈ {ω | Q j ω ≤ δ} := h
            rw [Set.indicator_of_mem hmem]
            simp [h]
          · have hmem : ω ∉ {ω | Q j ω ≤ δ} := h
            rw [Set.indicator_of_notMem hmem]
            simp [h]
      _ ≤ δ := sum_stopped_weights_le (w := fun i ↦ Y i ω ^ 2 * ((τ (i + 1) : ℝ) - τ i))
          (hw ω) hδ N
  -- The second moment of the stopped process at `T` is at most `δ`.
  have hXm : ∀ j, Measurable[ℱ (τ (j + 1))] fun ω ↦ B (τ (j + 1)) ω - B (τ j) ω := fun j ↦
    (hB.adapted _).sub ((hB.adapted _).mono (ℱ.mono (hle j)) le_rfl)
  have hX0 : ∀ j, ∫ ω, (B (τ (j + 1)) ω - B (τ j) ω) ∂P = 0 := fun j ↦ by
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _), hB.integral_eval,
      hB.integral_eval, sub_zero]
  have hXind : ∀ j (Z : Ω → ℝ), Measurable[ℱ (τ j)] Z →
      Z ⟂ᵢ[P] fun ω ↦ B (τ (j + 1)) ω - B (τ j) ω := fun j _ hZ ↦
    hB.indepFun_inc (hle j) hZ
  have hY'2 : ∀ j, Integrable (fun ω ↦ Y' j ω ^ 2) P := fun j ↦
    (MemLp.of_bound ((hY'm j).mono (ℱ.le _) le_rfl).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hY'b j ω)).integrable_sq
  have hsq : ∫ ω, I' T ω ^ 2 ∂P ≤ δ := by
    simp only [hI'T]
    rw [integral_sq_sum_mul_of_indepFun hτ hY'm hY'b hXm (fun j ↦ hB.memLp_inc _ _) hX0
      hXind N]
    calc ∑ j ∈ Finset.range N, (∫ ω, Y' j ω ^ 2 ∂P) *
          ∫ ω, (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 ∂P
        = ∑ j ∈ Finset.range N, ∫ ω, Y' j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hB.integral_inc_sq (hle j), integral_mul_const]
      _ = ∫ ω, ∑ j ∈ Finset.range N, Y' j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j) ∂P :=
          (integral_finsetSum _ fun j _ ↦ (hY'2 j).mul_const ((τ (j + 1) : ℝ) - τ j)).symm
      _ ≤ ∫ _ω, δ ∂P := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (sq_nonneg _) (hΔ j))
          (integrable_const δ) (Filter.Eventually.of_forall hpath)
      _ = δ := by simp
  have hL2 : MemLp (I' T) 2 P := by
    rw [show I' T = fun ω ↦ ∑ j ∈ Finset.range N, Y' j ω * (B (τ (j + 1)) ω - B (τ j) ω) from
      funext hI'T]
    exact memLp_finsetSum _ fun j _ ↦
      (memLp_top_of_bound ((hY'm j).mono (ℱ.le _) le_rfl).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hY'b j ω)).fun_mul (hB.memLp_inc _ _)
  -- Doob's inequality for the stopped process.
  have hdoob : P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖I' t ω‖ₑ} ≤
      ENNReal.ofReal (δ / ε ^ 2) := by
    refine (doob_maximal_ineq_banach hmart hcont (p := 2) one_le_two T hε).trans ?_
    have hlint : ∫⁻ ω, ‖I' T ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, I' T ω ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq
        (ae_of_all _ fun ω ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs]
    rw [hlint, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    calc 1 / ε ^ 2 * ∫ ω, I' T ω ^ 2 ∂P ≤ 1 / ε ^ 2 * δ :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = δ / ε ^ 2 := by ring
  -- Where the quadratic variation is at most `δ`, the stopped process is the process.
  have hsub : {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖elementaryIntegralProcess B ψ t ω‖ₑ} ⊆
      {ω | ENNReal.ofReal δ < ∫⁻ t, ENNReal.ofReal ((ψ.sum fun g c ↦ c * g.process t ω) ^ 2)
        ∂(timeVolume S T)} ∪ {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖I' t ω‖ₑ} := by
    intro ω hω
    by_cases h : ENNReal.ofReal δ <
        ∫⁻ t, ENNReal.ofReal ((ψ.sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume S T)
    · exact Or.inl h
    · refine Or.inr ?_
      rw [hQV, not_lt, ENNReal.ofReal_le_ofReal_iff hδ] at h
      have heq : ∀ j ∈ Finset.range N, Y' j ω = Y j ω := by
        intro j hj
        have hQj : ω ∈ {ω | Q j ω ≤ δ} := by
          change Q j ω ≤ δ
          rw [hQ j ω]
          exact (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Finset.mem_range.1 hj)) fun i _ _ ↦ hw ω i).trans h
        rw [hY' j, Set.indicator_of_mem hQj]
      have heqt : ∀ t, I' t ω = elementaryIntegralProcess B ψ t ω := by
        intro t
        rw [hI'apply, hI]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [heq j hj]
      change ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖I' t ω‖ₑ
      simp only [heqt]
      exact hω
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hdoob))

end AnalysisBase.Stochastic
