/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Interval

/-!
# Challenge: `H¹(I)` is a separable Hilbert space on an open interval

Targets for `AnalysisBase.Sobolev.IntervalBanach` (Brezis, Proposition 8.1, p. 203, case `p = 2`):
the Hilbert space `H¹(I)`, realized as the weak-derivative graph in `L²(I) ×₂ L²(I)`, is closed,
complete and separable, its norm and inner product are the integral formulas, and it is canonically
isomorphic to `W^{1,2}(I)`. The completeness statement is a theorem under the name of the instance
that proves it in the library.
-/

namespace AnalysisBase.Sobolev.Interval

open MeasureTheory Set Filter Topology
open TopologicalSpace (Opens)
open scoped ENNReal

/-- `H1.equivW1p` preserves the `L²(I)` function class (Brezis, Section 8.2, p. 202). -/
theorem H1.value_equivW1p {I : Opens ℝ} (u : H1 I) :
    Interval.value (H1.equivW1p I u) = H1.value u := by
  sorry

/-- `H1.equivW1p` preserves the `L²(I)` weak derivative class (Brezis, Section 8.2, p. 202). -/
theorem H1.weakDeriv_equivW1p {I : Opens ℝ} (u : H1 I) :
    Interval.weakDeriv (H1.equivW1p I u) = H1.weakDeriv u := by
  sorry

/-- The norm on `H¹(I)` is `√(‖H1.value u‖² + ‖H1.weakDeriv u‖²)`
(Brezis, Section 8.2, p. 203). -/
theorem H1.norm_eq {I : Opens ℝ} (u : H1 I) :
    ‖u‖ = √(‖H1.value u‖ ^ 2 + ‖H1.weakDeriv u‖ ^ 2) := by
  sorry

/-- The inner product on `H¹(I)` is the genuine integral `∫_I (u v + u' v')`, with integrable
integrand on `I` (Brezis, Section 8.2, p. 203). -/
theorem H1.inner_eq {I : Opens ℝ} (u v : H1 I) :
    Integrable (fun x => H1.value u x * H1.value v x + H1.weakDeriv u x * H1.weakDeriv v x)
      (volume.restrict (I : Set ℝ)) ∧
    inner ℝ u v =
      ∫ x in I, (H1.value u x * H1.value v x + H1.weakDeriv u x * H1.weakDeriv v x) := by
  sorry

/-- The weak-derivative graph `h1Graph I` is closed in `L²(I) ×₂ L²(I)`
(Brezis, Proposition 8.1, p. 203). -/
theorem h1Graph_isClosed (I : Opens ℝ) : IsClosed (h1Graph I : Set (H1Ambient I)) := by
  sorry

/-- **Proposition 8.1 (Brezis, p. 203)**: `H¹(I)` is complete, hence a real Hilbert space via its
inherited `InnerProductSpace ℝ (H1 I)` instance. -/
theorem h1_complete (I : Opens ℝ) : CompleteSpace (H1 I) := by
  sorry

/-- **Proposition 8.1 (Brezis, p. 203)**: `H¹(I)` is a separable Hilbert space. -/
theorem h1_separableSpace {I : Opens ℝ} : TopologicalSpace.SeparableSpace (H1 I) := by
  sorry

end AnalysisBase.Sobolev.Interval
