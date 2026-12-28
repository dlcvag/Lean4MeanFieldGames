/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: Sobolev and Poincaré inequalities for BV functions

Evans–Gariepy, revised edition, §5.6.1, Theorem 5.10(i)–(iii), printed pp. 216–217.
The three signatures are copied from the solution module and use only the BV specification.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- The global BV Sobolev inequality, with a positive constant depending only on dimension. -/
theorem bv_sobolev_inequality {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ f : E d → ℝ, MemBV univ f →
        eLpNorm f ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) volume ≤
          ENNReal.ofReal C₁ * variation univ f := by
  sorry

/-- Local integrability and finite variation on a ball imply integrability and the
BV Sobolev–Poincaré bound about the mean, uniformly over balls. -/
theorem bv_poincare_ball {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (x : E d) {r : ℝ}, 0 < r →
        ∀ {f : E d → ℝ},
          LocallyIntegrableOn f (ball x r) volume →
          variation (ball x r) f < ⊤ →
          IntegrableOn f (ball x r) volume ∧
            eLpNorm (fun y => f y - ⨍ z in ball x r, f z)
                ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) (volume.restrict (ball x r)) ≤
              ENNReal.ofReal C₂ * variation (ball x r) f := by
  sorry

/-- The BV Sobolev–Poincaré bound without subtracting the mean when a fixed positive
fraction of the ball is a zero set. -/
theorem bv_poincare_ball_zero_set {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (x : E d) {r : ℝ}, 0 < r →
        ∀ {f : E d → ℝ},
          LocallyIntegrableOn f (ball x r) volume →
          variation (ball x r) f < ⊤ →
          ENNReal.ofReal α * volume (ball x r) ≤
            volume (ball x r ∩ {y | f y = 0}) →
          eLpNorm f ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) (volume.restrict (ball x r)) ≤
            ENNReal.ofReal C₃ * variation (ball x r) f := by
  sorry

end AnalysisBase.BoundedVariation
