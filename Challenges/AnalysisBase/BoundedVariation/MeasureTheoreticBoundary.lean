/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.MeasureTheoreticBoundary

/-!
# Challenge: Borel measurability of the measure-theoretic exterior

For every subset `s` of Euclidean space, the measure-theoretic exterior of `s` (Evans–Gariepy,
Definition 5.13) is a Borel set (Evans–Gariepy, Lemma 5.9(i), printed p. 250).
-/

namespace AnalysisBase.BoundedVariation

/-- **Borel measurability of the measure-theoretic exterior** (Evans–Gariepy, Lemma 5.9(i),
p. 250). -/
theorem measurableSet_measureTheoreticExterior {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (measureTheoreticExterior s) := by
  sorry

end AnalysisBase.BoundedVariation
