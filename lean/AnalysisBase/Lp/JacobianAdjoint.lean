/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Jacobians and adjoints of linear maps

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Definition 3.4 and Theorem 3.6 (p. 111).

For a linear `L : ℝ^n → ℝ^m` the book writes `L = O ∘ S` (case `n ≤ m`, `O : ℝ^n → ℝ^m` with
`O* ∘ O = I`, `S : ℝ^n → ℝ^n` symmetric) or `L = S ∘ O*` (case `n ≥ m`, `O : ℝ^m → ℝ^n` with
`O* ∘ O = I`, `S : ℝ^m → ℝ^m` symmetric), and sets `[[L]] = |det S|`. Theorem 3.6 says
`[[L]]² = det (L* ∘ L)` for `n ≤ m` and `[[L]]² = det (L ∘ L*)` for `n ≥ m`.

The existence of such a factorization is Theorem 3.5 (polar decomposition), which is not proved
here. Theorem 3.6 is therefore stated, exactly as the book's proof uses it, for an arbitrary
factorization of the stated shape: `|det S|² = det (L* ∘ L)` whenever `L = O ∘ S`, with `O* ∘ O`
the identity and `S` symmetric (and likewise for `n ≥ m`). In particular `|det S|` depends only on
`L`, which is the book's remark that `[[L]]` is independent of the choices. The spaces are
arbitrary finite-dimensional real inner product spaces, of which `EuclideanSpace ℝ (Fin n)` is
the book's case.
-/

namespace AnalysisBase.Lp

open LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Jacobians and adjoints, case `n ≤ m`** (Evans–Gariepy, Theorem 3.6(i), p. 111).
If `L = O ∘ S` with `O* ∘ O = I` and `S` symmetric, then `|det S|² = det (L* ∘ L)`. -/
theorem abs_det_sq_eq_det_adjoint_comp (L O : E →ₗ[ℝ] F) (S : E →ₗ[ℝ] E)
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric) (hL : L = O ∘ₗ S) :
    |LinearMap.det S| ^ 2 = LinearMap.det (adjoint L ∘ₗ L) := by
  have hSadj : adjoint S = S := hS.adjoint_eq
  have h : adjoint L ∘ₗ L = S ∘ₗ S := by
    subst hL
    rw [adjoint_comp, hSadj]
    calc (S ∘ₗ adjoint O) ∘ₗ (O ∘ₗ S) = S ∘ₗ ((adjoint O ∘ₗ O) ∘ₗ S) := by
          simp only [LinearMap.comp_assoc]
      _ = S ∘ₗ S := by rw [hO]; rfl
  rw [h, LinearMap.det_comp, sq_abs, sq]

/-- **Jacobians and adjoints, case `n ≥ m`** (Evans–Gariepy, Theorem 3.6(ii), p. 111).
For `L : E → F` with `L = S ∘ O*`, where `O : F → E` has `O* ∘ O = I` and `S : F → F` is
symmetric, `|det S|² = det (L ∘ L*)`. -/
theorem abs_det_sq_eq_det_comp_adjoint (L : E →ₗ[ℝ] F) (O : F →ₗ[ℝ] E) (S : F →ₗ[ℝ] F)
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric)
    (hL : L = S ∘ₗ adjoint O) :
    |LinearMap.det S| ^ 2 = LinearMap.det (L ∘ₗ adjoint L) := by
  have h := abs_det_sq_eq_det_adjoint_comp (adjoint L) O S hO hS (by
    rw [hL, adjoint_comp, hS.adjoint_eq, adjoint_adjoint])
  rw [h, adjoint_adjoint]

end AnalysisBase.Lp
