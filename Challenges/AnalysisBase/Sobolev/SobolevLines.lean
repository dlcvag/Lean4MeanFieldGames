/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Sobolev functions and absolute continuity on lines

Independent contracts for the one-dimensional and coordinate-line characterizations in
Evans and Gariepy, Section 4.9, Theorems 4.20 and 4.21.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal ContDiff Topology

namespace AnalysisBase.Sobolev

/-- A prescribed locally Lᵖ weak derivative is equivalent to an almost-everywhere equal
representative that is absolutely continuous on compact intervals with that derivative. -/
theorem sobolev_one_variable_absolutelyContinuous {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g : ℝ → ℝ}
    (hu : ∀ K : Set ℝ, IsCompact K → MemLp u p (volume.restrict K))
    (hg : ∀ K : Set ℝ, IsCompact K → MemLp g p (volume.restrict K)) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ t, u t * deriv φ t = -∫ t, g t * φ t) ↔
    ∃ v : ℝ → ℝ,
      u =ᵐ[volume] v ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval v a b) ∧
      (∀ᵐ t : ℝ ∂volume, HasDerivAt v (g t) t) := by
  sorry

/-- A prescribed locally Lᵖ weak coordinate derivative is equivalent to a representative
that is absolutely continuous along almost every parallel line with that line derivative. -/
theorem sobolev_restricted_to_lines {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (i : Fin n) {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → MemLp u p (volume.restrict K))
    (hg : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → MemLp g p (volume.restrict K)) :
    (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) = -∫ x, g x * φ x) ↔
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      u =ᵐ[volume] v ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
        (∀ a b : ℝ, a ≤ b →
          AbsolutelyContinuousOnInterval
            (fun t => v (x + t • EuclideanSpace.single i (1 : ℝ))) a b) ∧
        (∀ᵐ t : ℝ ∂volume,
          HasDerivAt (fun s => v (x + s • EuclideanSpace.single i (1 : ℝ)))
            (g (x + t • EuclideanSpace.single i (1 : ℝ))) t) := by
  sorry

end AnalysisBase.Sobolev
