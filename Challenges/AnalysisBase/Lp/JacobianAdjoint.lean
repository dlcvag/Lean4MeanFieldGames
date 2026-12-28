/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Jacobians and adjoints of linear maps

Identities relating `|det S| ^ 2` in polar-type factorizations `L = O ∘ S` and `L = S ∘ O*` to
`det (L* ∘ L)` and `det (L ∘ L*)` on finite-dimensional real inner product spaces (Evans-Gariepy,
Theorem 3.6).
-/

namespace AnalysisBase.Lp

open LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Jacobians and adjoints, case `n ≤ m`** (Evans-Gariepy, Theorem 3.6(i), p. 111).
If `L = O ∘ S` with `O* ∘ O = I` and `S` symmetric, then `|det S|² = det (L* ∘ L)`. -/
theorem abs_det_sq_eq_det_adjoint_comp (L O : E →ₗ[ℝ] F) (S : E →ₗ[ℝ] E)
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric) (hL : L = O ∘ₗ S) :
    |LinearMap.det S| ^ 2 = LinearMap.det (adjoint L ∘ₗ L) := by
  sorry

/-- **Jacobians and adjoints, case `n ≥ m`** (Evans-Gariepy, Theorem 3.6(ii), p. 111).
For `L : E → F` with `L = S ∘ O*`, where `O : F → E` has `O* ∘ O = I` and `S : F → F` is
symmetric, `|det S|² = det (L ∘ L*)`. -/
theorem abs_det_sq_eq_det_comp_adjoint (L : E →ₗ[ℝ] F) (O : F →ₗ[ℝ] E) (S : F →ₗ[ℝ] F)
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric)
    (hL : L = S ∘ₗ adjoint O) :
    |LinearMap.det S| ^ 2 = LinearMap.det (L ∘ₗ adjoint L) := by
  sorry

end AnalysisBase.Lp
