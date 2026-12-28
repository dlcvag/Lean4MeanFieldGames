/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: subgradients and biconjugation
-/

namespace AnalysisBase.Convex

/-- **Subgradients at points of continuity.** A convex function on an open convex set, continuous at
a point, has a continuous linear subgradient there. -/
theorem exists_subgradient_of_continuousAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} (hU : IsOpen U) (hf : ConvexOn ℝ U f) {x : X} (hx : x ∈ U)
    (hcont : ContinuousAt f x) :
    ∃ φ : StrongDual ℝ X, ∀ y ∈ U, f x + φ (y - x) ≤ f y := by
  sorry

/-- **Fenchel–Moreau.** A function with values in `(-∞, ∞]` whose epigraph is closed and convex is
the supremum of its continuous affine minorants. -/
theorem eq_iSup_affine_minorants {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hclosed : IsClosed {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, f x ≠ ⊥) (x : X) :
    f x = ⨆ (φ : StrongDual ℝ X) (c : ℝ) (_ : ∀ y, ((φ y + c : ℝ) : EReal) ≤ f y),
      ((φ x + c : ℝ) : EReal) := by
  sorry

end AnalysisBase.Convex
