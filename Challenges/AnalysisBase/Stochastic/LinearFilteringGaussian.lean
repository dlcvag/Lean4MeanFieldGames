/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering

/-!
# Challenge: the state and the observations form a Gaussian process (Øksendal, Lemma 6.2.3)

Target statement for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.3, in the
one-dimensional linear filtering problem (6.2.3), (6.2.4) (`IsLinearFilteringProblem`).

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess`: the process
  `M_t = (X_t, Z_t) ∈ ℝ²` is a Gaussian process: for all times `t₁, …, t_k`, the vector
  `(M_{t₁}, …, M_{t_k})` is normal.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The state and the observations form a Gaussian process** (Øksendal, Lemma 6.2.3): in the
one-dimensional linear filtering problem (6.2.3), (6.2.4), the process
`M_t = (X_t, Z_t) ∈ ℝ²` is a Gaussian process. -/
theorem IsLinearFilteringProblem.isGaussianProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) :
    IsGaussianProcess (fun t ω ↦ (X t ω, Z t ω)) P := by
  sorry

end AnalysisBase.Stochastic
