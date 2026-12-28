/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Affine constraints and their conjugates

The subspace-annihilator formula is Brezis, §1.4, Example 2, p. 14, combined with the
translation and affine-perturbation identities of Ekeland–Temam, I §4, p. 17. The closedness
result uses continuity of the affine functional. These are the abstract ingredients for
Gomes–Ricciardi (2026), `final_version.tex`, lines 1132–1146 and 1211–1254.
-/

open Set
open scoped Classical

namespace AnalysisBase.Convex

/-- The conjugate of an affine functional restricted to an affine subspace. -/
theorem affine_constraint_conjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (x₀ : E)
    (ℓ p : StrongDual ℝ E) (c : ℝ) :
    AnalysisBase.Convex.conjugate
      (fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤) p =
      if ∀ v ∈ S, p v = ℓ v then (((p - ℓ) x₀ - c : ℝ) : EReal) else ⊤ := by
  sorry

/-- A closed affine constraint with a continuous affine cost is proper, closed, and convex. -/
theorem affine_constraint_proper_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    (x₀ : E) (ℓ : StrongDual ℝ E) (c : ℝ) :
    let f : E → EReal :=
      fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤
    AnalysisBase.Convex.IsProper f ∧ LowerSemicontinuous f ∧
      ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) := by
  sorry

end AnalysisBase.Convex
