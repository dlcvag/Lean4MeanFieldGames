/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The derivative of a left inverse of a locally Lipschitz map
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory

/-- **Derivative of a left inverse** (Evans–Gariepy, Theorem 3.3(ii), p. 107): if
`f, g : ℝ^n → ℝ^n` are locally Lipschitz continuous and `Y := {x | g (f x) = x}`, then
`Df(x)` and `Dg(f x)` exist and `Dg(f x) Df(x) = I` for `ℒⁿ`-a.e. `x ∈ Y`. Differentiability is
part of the conclusion, since `fderiv` is `0` where a map is not differentiable. -/
theorem ae_fderiv_comp_eq_id_of_locallyLipschitz {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂volume.restrict {x | g (f x) = x},
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g (f x) ∧
        (fderiv ℝ g (f x)).comp (fderiv ℝ f x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  sorry

end AnalysisBase.GeometricMeasure
