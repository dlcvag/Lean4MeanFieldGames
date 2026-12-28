/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Convexity and strict convexity through the Gâteaux derivative
-/

open Set

namespace AnalysisBase.Convex

/-- **Proposition I.5.4, non-strict equivalence** (Ekeland and Témam 1999, Chapter I, Section 5.2,
pp. 24–25). -/
theorem convexOn_iff_tangent_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, F u + F' u (v - u) ≤ F v := by
  sorry

/-- **Proposition I.5.4, strict equivalence** (Ekeland and Témam 1999, Chapter I, Section 5.2,
p. 25). -/
theorem strictConvexOn_iff_tangent_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → F u + F' u (v - u) < F v := by
  sorry

/-- **Proposition I.5.5** (Ekeland and Témam 1999, Chapter I, Section 5.2, pp. 25–26). -/
theorem convexOn_iff_monotone_gateaux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, 0 ≤ (F' u - F' v) (u - v) := by
  sorry

/-- **Strict companion to Proposition I.5.5 (addition)**. -/
theorem strictConvexOn_iff_strictMono_gateaux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < (F' u - F' v) (u - v) := by
  sorry

end AnalysisBase.Convex
