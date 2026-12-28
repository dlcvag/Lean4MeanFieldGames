/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: The coarea formula for BV functions

Superlevel-set variation is measurable, its integral equals the variation of a BV function,
and finiteness of that integral characterizes BV among integrable functions on an open set.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- The superlevel-set variation of a BV function is Borel measurable in the level. -/
theorem bv_levelSet_perimeter_measurable {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    Measurable (fun t : ℝ => variation Ω (Set.indicator {x : E d | t < u x} 1)) := by
  sorry

/-- Almost every superlevel set of a BV function has finite variation, and the integral of
these variations is the variation of the function. -/
theorem bv_coarea_formula {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    (∀ᵐ t : ℝ ∂volume, variation Ω (Set.indicator {x : E d | t < u x} 1) < ⊤) ∧
    variation Ω u = ∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1) := by
  sorry

/-- An integrable function with finite integral of its superlevel-set variations is BV. -/
theorem bv_coarea_converse {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hper : (∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1)) < ⊤) :
    MemBV Ω u := by
  sorry

end AnalysisBase.BoundedVariation
