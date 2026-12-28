/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: extension of Lipschitz mappings into Euclidean space

Extending a `K`-Lipschitz map from a subset of a pseudometric space into `ℝ^m` (Euclidean norm) to
a `(√m · K)`-Lipschitz map on the whole space (Evans-Gariepy, Theorem 3.1).
-/

namespace AnalysisBase.Lp

open scoped NNReal

/-- **Extension of Lipschitz mappings** (Evans-Gariepy, Theorem 3.1, p. 102). If `f : α → ℝ^m`
(Euclidean norm) is `K`-Lipschitz on `A`, there is a `√m · K`-Lipschitz map on all of `α`
agreeing with `f` on `A`. -/
theorem exists_lipschitzWith_extension {α : Type*} [PseudoMetricSpace α] {m : ℕ}
    {f : α → EuclideanSpace ℝ (Fin m)} {A : Set α} {K : ℝ≥0}
    (hf : LipschitzOnWith K f A) :
    ∃ g : α → EuclideanSpace ℝ (Fin m),
      LipschitzWith (NNReal.sqrt m * K) g ∧ Set.EqOn g f A := by
  sorry

end AnalysisBase.Lp
