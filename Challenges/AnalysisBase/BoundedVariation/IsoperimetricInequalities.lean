/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: isoperimetric and relative isoperimetric inequalities

Global and relative ball isoperimetric inequalities in `ℝ^d` (`d ≥ 2`) in terms of the variational
perimeter `variation` of characteristic functions (Evans-Gariepy, Theorem 5.11).
-/

set_option autoImplicit false

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

/-- **Isoperimetric inequality** (Evans-Gariepy, Theorem 5.11(i), p. 217). -/
theorem isoperimetric_inequality {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ S : Set (E d), MeasurableSet S → Bornology.IsBounded S →
      variation univ (S.indicator (fun _ => (1 : ℝ))) < ⊤ →
        volume S ^ (1 - 1 / (d : ℝ)) ≤
          ENNReal.ofReal C₁ * variation univ (S.indicator (fun _ => (1 : ℝ))) := by
  sorry

/-- **Relative isoperimetric inequality** (Evans-Gariepy, Theorem 5.11(ii), p. 217). -/
theorem relative_isoperimetric_inequality {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (x : E d) {r : ℝ}, 0 < r → ∀ S : Set (E d), MeasurableSet S →
      (min (volume (ball x r ∩ S)) (volume (ball x r \ S))) ^ (1 - 1 / (d : ℝ)) ≤
        ENNReal.ofReal (2 * C₂) * variation (ball x r) (S.indicator (fun _ => (1 : ℝ))) := by
  sorry

end AnalysisBase.BoundedVariation
