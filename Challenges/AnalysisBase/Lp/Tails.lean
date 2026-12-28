/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Lp.Tails

/-!
# Challenge: finite families have uniform `Lᵖ` tails

A finite family of `Lᵖ` functions on `ℝᵈ` has uniform `Lᵖ` tails, for `p < ∞`.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- A finite family of `Lᵖ` functions on `ℝᵈ` has uniform `Lᵖ` tails, for `p < ∞`. -/
theorem hasUniformLpTails_of_finite {d : ℕ} {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ι → EuclideanSpace ℝ (Fin d) → E}
    (hf : ∀ i, MemLp (f i) p volume) : HasUniformLpTails p f := by
  sorry

end AnalysisBase.Lp
