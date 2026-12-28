/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Spec.Stochastic.BrownianMotion

/-!
# Brownian motion: first properties

The measure of an `n`-dimensional pre-Brownian motion is a probability measure, and the motion is
at its starting point at time `0` almost surely, as Øksendal observes in Definition 2.2.1.

## Main results

* `AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure`: `P` is a probability measure.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.ae_eq_start`: `B 0 = x` almost surely.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_sq`: `E|B t - B s|² = n (t - s)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The measure of a pre-Brownian motion is a probability measure: independence of the coordinate
processes already gives `P univ = 1`, even in dimension `0`. -/
theorem IsPreBrownianMotion.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    IsProbabilityMeasure P :=
  iIndep.isProbabilityMeasure hB.iIndepFun_coord

/-- A pre-Brownian motion started at `x` is at `x` at time `0` almost surely, that is
`P(B₀ = x) = 1` (Øksendal, Definition 2.2.1). -/
theorem IsPreBrownianMotion.ae_eq_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    ∀ᵐ ω ∂P, B 0 ω = x := by
  have h : ∀ᵐ ω ∂P, ∀ i, B 0 ω i - x i = 0 :=
    ae_all_iff.2 fun i ↦ (hB.isPreBrownianReal_coord i).eval_zero_ae_eq_zero
  filter_upwards [h] with ω hω
  ext i
  exact sub_eq_zero.1 (hω i)

/-- The mean square increment of an `n`-dimensional pre-Brownian motion over `[s, t]` is
`n (t - s)` (Øksendal, (2.2.10)). -/
theorem IsPreBrownianMotion.integral_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 2 ∂P = n * ((t : ℝ) - s) := by
  have hlaw : ∀ i, HasLaw (fun ω ↦ B t ω i - B s ω i)
      (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P := by
    intro i
    have h := (hB.isPreBrownianReal_coord i).hasLaw_sub t s
    convert h using 1
    all_goals first
      | rfl
      | (funext ω; simp only [Pi.sub_apply]; ring)
  have hdist : ((nndist (t : ℝ) (s : ℝ) : ℝ≥0) : ℝ) = (t : ℝ) - s := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
  have hsq : ∀ i, ∫ ω, (B t ω i - B s ω i) ^ 2 ∂P = (t : ℝ) - s := by
    intro i
    have h0 : P[fun ω ↦ B t ω i - B s ω i] = 0 := by
      rw [(hlaw i).integral_eq, integral_id_gaussianReal]
    rw [← variance_of_integral_eq_zero (hlaw i).aemeasurable h0, (hlaw i).variance_eq,
      variance_id_gaussianReal, hdist]
  have hint : ∀ i, Integrable (fun ω ↦ (B t ω i - B s ω i) ^ 2) P := fun i ↦
    ((hlaw i).memLp (memLp_id_gaussianReal' 2 (by simp))).integrable_sq
  calc ∫ ω, ‖B t ω - B s ω‖ ^ 2 ∂P = ∫ ω, ∑ i, (B t ω i - B s ω i) ^ 2 ∂P := by
        congr 1
        funext ω
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
    _ = ∑ i, ∫ ω, (B t ω i - B s ω i) ^ 2 ∂P := integral_finsetSum _ fun i _ ↦ hint i
    _ = n * ((t : ℝ) - s) := by
        simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end AnalysisBase.Stochastic
