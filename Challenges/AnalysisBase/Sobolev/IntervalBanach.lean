/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Interval

/-!
# Challenge: The Sobolev space W^{1,p} on an open interval is a Banach space

Targets for `AnalysisBase.Sobolev.IntervalBanach` (Brezis, Proposition 8.1, pp. 203–204): the
weak-derivative graph is closed, so `W^{1,p}(I)` is complete; it is reflexive for `1 < p < ∞` and
separable for `p < ∞`. The completeness statement is a theorem under the name of the instance
that proves it in the library.
-/

namespace AnalysisBase.Sobolev.Interval

open MeasureTheory Set Filter Topology
open TopologicalSpace (Opens)
open scoped ENNReal

/-- The weak-derivative graph `weakDerivGraph I p` is closed in `L^p(I) ×₁ L^p(I)` for
`1 ≤ p ≤ ∞` (Brezis, Proposition 8.1, pp. 203–204). -/
theorem weakDerivGraph_isClosed (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakDerivGraph I p : Set (Ambient I p)) := by
  sorry

/-- **Proposition 8.1 (Brezis, p. 203)**: `W^{1,p}(I)` is a Banach space for `1 ≤ p ≤ ∞`. -/
theorem w1p_complete (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (W1p I p) := by
  sorry

/-- **Proposition 8.1 (Brezis, p. 203)**: `W^{1,p}(I)` is reflexive for `1 < p < ∞`. -/
theorem reflexive {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p I p)) := by
  sorry

/-- **Proposition 8.1 (Brezis, p. 203)**: `W^{1,p}(I)` is separable for `1 ≤ p < ∞`. -/
theorem separableSpace {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (W1p I p) := by
  sorry

end AnalysisBase.Sobolev.Interval
