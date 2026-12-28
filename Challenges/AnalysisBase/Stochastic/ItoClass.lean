/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: the class `V(S, T)` is closed and contains the elementary processes

Target statements for Øksendal, *Stochastic Differential Equations*, Definition 3.1.4 and (3.1.9):
the class `V(S, T)` is a closed subspace of `L²(dt ⊗ P)` on `[S, T] × Ω`, and the closure of the
elementary processes lies in it.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **`V(S, T)` is closed** in `L²(dt ⊗ P)` (Øksendal, Definition 3.1.4): an `L²` limit of jointly
measurable adapted processes has a jointly measurable adapted representative. -/
theorem isClosed_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (S T : ℝ≥0) :
    IsClosed (itoClass ℱ P S T : Set (Lp ℝ 2 ((timeVolume S T).prod P))) := by
  sorry

/-- **The elementary processes lie in `V(S, T)`** (Øksendal (3.1.9): "a function `φ ∈ V` is
called elementary"), and so does their closure. -/
theorem elementaryClosure_le_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S T : ℝ≥0) :
    elementaryClosure ℱ P S T ≤ itoClass ℱ P S T := by
  sorry

end AnalysisBase.Stochastic
