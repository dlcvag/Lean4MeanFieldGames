/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: a set of reals that is not Lebesgue measurable

Independent challenge statement for `AnalysisBase.Lp.VitaliSet`.
-/

open MeasureTheory

namespace AnalysisBase.Lp

/-- **Friedman, Theorem 1.6.1** (printed p. 14): there exists a set on the real line that is not
Lebesgue measurable. Lebesgue measurability is measurability for the completion of Lebesgue
measure, which is `NullMeasurableSet · volume`. -/
theorem exists_not_nullMeasurableSet_real :
    ∃ s : Set ℝ, ¬ NullMeasurableSet s volume := by
  sorry

end AnalysisBase.Lp
