/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Lasry-Lions monotonicity as a positive semidefinite matrix
-/

open Set

namespace MFG.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lasry-Lions pairing versus the Hessian-type matrix.** If `S ⊆ ℝ × E` is open and convex and
`G` is `C²` on `S`, then the Lasry-Lions pairing is nonnegative for all pairs in `S` iff the
quadratic form of the matrix `M_H` is nonnegative at every point of `S`. -/
theorem lasryLions_pairing_nonneg_iff_form_nonneg {S : Set (ℝ × E)} (hSo : IsOpen S)
    (hSc : Convex ℝ S) {G : ℝ × E → ℝ} (hG : ContDiffOn ℝ 2 G S) :
    (∀ z₁ ∈ S, ∀ z₂ ∈ S, 0 ≤ -(G z₁ - G z₂) * (z₁.1 - z₂.1) +
        (z₁.1 * fderiv ℝ G z₁ (0, z₁.2 - z₂.2) - z₂.1 * fderiv ℝ G z₂ (0, z₁.2 - z₂.2))) ↔
      ∀ z ∈ S, ∀ (μ : ℝ) (π : E), 0 ≤ -fderiv ℝ G z (1, 0) * μ ^ 2 +
        z.1 * fderiv ℝ (fderiv ℝ G) z (1, 0) (0, π) * μ +
        z.1 * fderiv ℝ (fderiv ℝ G) z (0, π) (0, π) := by
  sorry

end MFG.Uniqueness
