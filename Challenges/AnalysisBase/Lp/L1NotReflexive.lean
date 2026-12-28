/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Non-Reflexivity of `L¹(Ω)`

Independent challenge statement for `AnalysisBase.Lp.L1NotReflexive`.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Friedman, Corollary 4.14.7** (printed p. 181): for `0 < n` and any nonempty open subset
`Ω ⊆ ℝⁿ`, the real Banach space `L¹(Ω)` is not reflexive. -/
theorem not_reflexive_l1_open {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 (volume.restrict Ω))) := by
  sorry

end AnalysisBase.Lp
