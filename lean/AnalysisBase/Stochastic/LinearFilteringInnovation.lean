/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.LinearFilteringEstimateVersion
import AnalysisBase.Stochastic.LinearFilteringInnovationBasic

/-! # The innovation process of the linear filtering problem (Øksendal, Lemma 6.2.5)

This module gathers the solution of the challenge
`Challenges/AnalysisBase/Stochastic/LinearFilteringInnovation.lean`. In the one-dimensional linear
filtering problem, with `X̂_s` a jointly measurable version of the estimate
`P_{L(Z, s)} X_s` (`AnalysisBase.Stochastic.IsFilteringEstimate`), the innovation process
`N_t = Z_t - ∫_0^t G(s) X̂_s ds` (`AnalysisBase.Stochastic.innovation`) has

* (i) orthogonal increments,
* (ii) `E[N_t²] = ∫_0^t D(s)² ds`,
* (iv) a Gaussian law,

and such a version exists. Part (iii), `L(N, t) = L(Z, t)`, is in
`AnalysisBase.Stochastic.LinearFilteringInnovationSpace`; its inclusion `L(N, t) ⊆ L(Z, t)` is
here.

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_isFilteringEstimate`
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_innovation`
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero`
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_sq`
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_le`
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess_innovation` -/
