/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Closable linear operators (sequential criterion)

Target statements for `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint` that do not depend on
definitions outside `Spec/` and `Interface/`:

* `AnalysisBase.FunctionalAnalysis.isClosable_iff_exists_least_closed_extension`
* `AnalysisBase.FunctionalAnalysis.isClosable_iff_tendsto_eq_zero`

The remaining theorems in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint` depend on
`banachAdjoint`, which is defined in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint` outside
`Spec/` and `Interface/`.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Friedman, Definition 4.7.2 (printed p. 145).** Equivalence between Mathlib's
`LinearPMap.IsClosable` (the closure of the graph of `T` in `E × F` is the graph of a partial
linear operator) and Friedman's definition that `T` admits a closure `S`—a closed linear extension
of `T` contained in every closed linear extension `S'` of `T`. -/
theorem isClosable_iff_exists_least_closed_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ.[ℝ] F) :
    T.IsClosable ↔
      ∃ S : E →ₗ.[ℝ] F, S.IsClosed ∧ T ≤ S ∧
        ∀ S' : E →ₗ.[ℝ] F, S'.IsClosed → T ≤ S' → S ≤ S' := by
  sorry

/-- **Friedman, Theorem 4.7.1 (printed p. 145).** Let `T : E →ₗ.[ℝ] F` be a partially defined
linear operator between real normed spaces. Then `T` is closable (`T.IsClosable`, equivalently has
a smallest closed linear extension by `isClosable_iff_exists_least_closed_extension`) if and only
if for every sequence `u : ℕ → T.domain` and every `y : F`, `(u n : E) → 0` in `E` and
`T (u n) → y` in `F` imply `y = 0`. -/
theorem isClosable_iff_tendsto_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ.[ℝ] F) :
    T.IsClosable ↔
      ∀ (u : ℕ → T.domain) (y : F),
        Tendsto (fun n => (u n : E)) atTop (𝓝 0) →
        Tendsto (fun n => T (u n)) atTop (𝓝 y) → y = 0 := by
  sorry

end AnalysisBase.FunctionalAnalysis
