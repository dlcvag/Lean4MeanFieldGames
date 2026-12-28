/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering
import AnalysisBase.Spec.Stochastic.LinearFilteringInnovation

/-!
# Challenge: the innovations span the observations (Øksendal, Lemma 6.2.5 (iii))

Target statement for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.5 (iii), in the
one-dimensional linear filtering problem (6.2.3), (6.2.4) (`IsLinearFilteringProblem`), for the
innovation process (6.2.12) `N_t = Z_t - ∫_0^t G(s) X̂_s ds` (`innovation`), where `X̂` is a jointly
measurable version of the estimate `X̂_s = P_{L(Z, s)}(X_s)` (`IsFilteringEstimate`).

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_eq`:
  `L(N, t) = L(Z, t)` for all `t ≥ 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The innovations span the observations** (Øksendal, Lemma 6.2.5 (iii)): in the
one-dimensional linear filtering problem, `L(N, t) = L(Z, t)` for all `t ≥ 0`: the closures in
`L²(P)` of the linear combinations of `1` and the `N_s`, `s ≤ t`, and of `1` and the `Z_s`,
`s ≤ t`, are equal. -/
theorem IsLinearFilteringProblem.linearClosedSpan_innovation_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    linearClosedSpan (innovation Z Xhat G) P t = linearClosedSpan Z P t := by
  sorry

end AnalysisBase.Stochastic
