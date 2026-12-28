/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Differentiability of locally Lipschitz maps on level sets
-/

namespace AnalysisBase.Lp

open MeasureTheory

/-- **Differentiability of locally Lipschitz maps on level sets** (Evans–Gariepy, Theorem 3.3(i),
p. 107): if `f : ℝ^n → ℝ^m` is locally Lipschitz continuous and `Z := {x ∈ ℝ^n | f x = 0}`, then
`Df(x) = 0` (in the non-vacuous Fréchet sense `HasFDerivAt f 0 x`) for `ℒⁿ`-a.e. `x ∈ Z`. -/
theorem ae_hasFDerivAt_zero_of_locallyLipschitz {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂volume.restrict {x | f x = 0},
      HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  sorry

/-- Unrestricted almost-everywhere form of `ae_hasFDerivAt_zero_of_locallyLipschitz`. -/
theorem ae_hasFDerivAt_zero_of_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂volume, f x = 0 →
      HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  sorry

end AnalysisBase.Lp
