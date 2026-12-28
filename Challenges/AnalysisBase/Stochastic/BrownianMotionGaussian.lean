/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Spec.Stochastic.BrownianMotion

/-!
# Challenge: Brownian motion is a Gaussian process with independent increments

Target statements for `AnalysisBase.Stochastic.BrownianMotionGaussian`, from Øksendal, *Stochastic
Differential Equations*, Section 2.2, properties (i) and (ii): (2.2.3), (2.2.6), (2.2.7) and
(2.2.11).

* `AnalysisBase.Stochastic.IsPreBrownianMotion.isGaussianProcess`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.covariance_eval_coord`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.hasLaw_multivariateGaussian`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.hasIndepIncrements`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.iIndepFun_eval_increments`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- An `n`-dimensional pre-Brownian motion is a Gaussian process: for every finite set of times
the joint law of the values of `B` at those times is Gaussian (Øksendal, (2.2.3)). -/
theorem IsPreBrownianMotion.isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    IsGaussianProcess B P := by
  sorry

/-- The covariance of the coordinates `B_s^{(i)}` and `B_t^{(j)}` of an `n`-dimensional
pre-Brownian motion is `min(s, t)` if `i = j` and `0` otherwise: these are the entries of
Øksendal's covariance matrix (2.2.7). -/
theorem IsPreBrownianMotion.covariance_eval_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) (i j : Fin n) :
    cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; P] = if i = j then min (s : ℝ) t else 0 := by
  sorry

/-- For times `t₁, …, t_k`, the vector `Z = (B_{t_a}^{(i)})_{(a, i)}` of `ℝ^{k × n}` has the
multinormal law with mean `(x, …, x)` and covariance matrix `min(t_a, t_b) δ_{ij}`
(Øksendal, (2.2.3) with (2.2.6) and (2.2.7)). -/
theorem IsPreBrownianMotion.hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {k : ℕ} (t : Fin k → ℝ≥0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin k × Fin n ↦ B (t p.1) ω p.2))
      (multivariateGaussian (WithLp.toLp 2 (fun p : Fin k × Fin n ↦ x p.2))
        (Matrix.of fun p q : Fin k × Fin n ↦ if p.2 = q.2 then min (t p.1 : ℝ) (t q.1) else 0))
      P := by
  sorry

/-- An `n`-dimensional pre-Brownian motion has independent increments: for monotone times
`t₀ ≤ t₁ ≤ ⋯ ≤ t_k` the increments `B_{t₁} - B_{t₀}, …, B_{t_k} - B_{t_{k-1}}` are independent
(Øksendal, (2.2.11)). -/
theorem IsPreBrownianMotion.hasIndepIncrements {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    HasIndepIncrements B P := by
  sorry

/-- Øksendal's (2.2.11) as printed: for monotone times `t₀ ≤ t₁ ≤ ⋯ ≤ t_k`, the random vectors
`B_{t₀}, B_{t₁} - B_{t₀}, …, B_{t_k} - B_{t_{k-1}}` are independent. -/
theorem IsPreBrownianMotion.iIndepFun_eval_increments {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun i ω ↦ if i = 0 then B (t 0) ω else B (t i) ω - B (t (i - 1)) ω) P := by
  sorry

end AnalysisBase.Stochastic
