/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.PolarDecomposition
import AnalysisBase.Lp.JacobianAdjoint
import AnalysisBase.Lp.BinetCauchy

/-!
# The Jacobian of a linear map

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorems 3.5, 3.6 and 3.7 (pp. 109–112), assembled.

For a linear `L : E → F` between finite-dimensional real inner product spaces the book writes
`L = O ∘ S` (`dim E ≤ dim F`) or `L = S ∘ O*` (`dim E ≥ dim F`) with `S` symmetric and `O* ∘ O = I`,
and defines `[[L]] = |det S|`. Here the Jacobian is not a new definition: it is `|det S|` for any
such factorization. We prove that factorizations exist, that `|det S|² = det (L* ∘ L)` (resp.
`det (L ∘ L*)`) for *every* factorization (so `|det S|` is independent of the choice), that the
Jacobians of `L` and `L*` agree, and, for the map of a real matrix `A`, that this is
`det (Aᵀ A) = ∑_λ (det (A.submatrix λ _root_.id))²` (Binet–Cauchy).
-/

namespace AnalysisBase.Lp

open LinearMap Matrix Module

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Jacobian, case `n ≤ m`** (Evans–Gariepy, Theorems 3.5(i) and 3.6(i)). A polar decomposition
`L = O ∘ S` exists, and for every such decomposition `|det S|² = det (L* ∘ L)`. -/
theorem exists_polar_decomposition_abs_det_sq_of_finrank_le (L : E →ₗ[ℝ] F)
    (h : finrank ℝ E ≤ finrank ℝ F) :
    ∃ (S : E →ₗ[ℝ] E) (O : E →ₗ[ℝ] F),
      S.IsSymmetric ∧ adjoint O ∘ₗ O = LinearMap.id ∧ L = O ∘ₗ S ∧
      ∀ (S' : E →ₗ[ℝ] E) (O' : E →ₗ[ℝ] F), S'.IsSymmetric → adjoint O' ∘ₗ O' = LinearMap.id →
        L = O' ∘ₗ S' → |LinearMap.det S'| ^ 2 = LinearMap.det (adjoint L ∘ₗ L) := by
  obtain ⟨S, O, hS, hO, hL⟩ := exists_polar_decomposition_of_finrank_le L h
  exact ⟨S, O, hS, hO, hL, fun S' O' hS' hO' hL' =>
    abs_det_sq_eq_det_adjoint_comp L O' S' hO' hS' hL'⟩

/-- **Jacobian, case `n ≥ m`** (Evans–Gariepy, Theorems 3.5(ii) and 3.6(ii)). A polar
decomposition `L = S ∘ O*` exists, and for every such decomposition
`|det S|² = det (L ∘ L*)`. -/
theorem exists_polar_decomposition_abs_det_sq_of_finrank_ge (L : E →ₗ[ℝ] F)
    (h : finrank ℝ F ≤ finrank ℝ E) :
    ∃ (S : F →ₗ[ℝ] F) (O : F →ₗ[ℝ] E),
      S.IsSymmetric ∧ adjoint O ∘ₗ O = LinearMap.id ∧ L = S ∘ₗ adjoint O ∧
      ∀ (S' : F →ₗ[ℝ] F) (O' : F →ₗ[ℝ] E), S'.IsSymmetric → adjoint O' ∘ₗ O' = LinearMap.id →
        L = S' ∘ₗ adjoint O' → |LinearMap.det S'| ^ 2 = LinearMap.det (L ∘ₗ adjoint L) := by
  obtain ⟨S, O, hS, hO, hL⟩ := exists_polar_decomposition_of_finrank_ge L h
  exact ⟨S, O, hS, hO, hL, fun S' O' hS' hO' hL' =>
    abs_det_sq_eq_det_comp_adjoint L O' S' hO' hS' hL'⟩

/-- The Jacobian `|det S|` does not depend on the polar decomposition, case `n ≤ m`. -/
theorem abs_det_eq_abs_det_of_polar_le {L O₁ O₂ : E →ₗ[ℝ] F} {S₁ S₂ : E →ₗ[ℝ] E}
    (hO₁ : adjoint O₁ ∘ₗ O₁ = LinearMap.id) (hS₁ : S₁.IsSymmetric) (hL₁ : L = O₁ ∘ₗ S₁)
    (hO₂ : adjoint O₂ ∘ₗ O₂ = LinearMap.id) (hS₂ : S₂.IsSymmetric) (hL₂ : L = O₂ ∘ₗ S₂) :
    |LinearMap.det S₁| = |LinearMap.det S₂| := by
  have h := (abs_det_sq_eq_det_adjoint_comp L O₁ S₁ hO₁ hS₁ hL₁).trans
    (abs_det_sq_eq_det_adjoint_comp L O₂ S₂ hO₂ hS₂ hL₂).symm
  exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).1 h

/-- The Jacobian `|det S|` does not depend on the polar decomposition, case `n ≥ m`. -/
theorem abs_det_eq_abs_det_of_polar_ge {L : E →ₗ[ℝ] F} {O₁ O₂ : F →ₗ[ℝ] E}
    {S₁ S₂ : F →ₗ[ℝ] F}
    (hO₁ : adjoint O₁ ∘ₗ O₁ = LinearMap.id) (hS₁ : S₁.IsSymmetric)
    (hL₁ : L = S₁ ∘ₗ adjoint O₁)
    (hO₂ : adjoint O₂ ∘ₗ O₂ = LinearMap.id) (hS₂ : S₂.IsSymmetric)
    (hL₂ : L = S₂ ∘ₗ adjoint O₂) :
    |LinearMap.det S₁| = |LinearMap.det S₂| := by
  have h := (abs_det_sq_eq_det_comp_adjoint L O₁ S₁ hO₁ hS₁ hL₁).trans
    (abs_det_sq_eq_det_comp_adjoint L O₂ S₂ hO₂ hS₂ hL₂).symm
  exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).1 h

/-- **Jacobians of `L` and `L*` agree** (Evans–Gariepy, Theorem 3.6). If `L = O ∘ S` is a polar
decomposition (`dim E ≤ dim F`), then `L* = S ∘ O*` is one of the other shape, with the same `S`;
and for any decomposition `L* = S' ∘ O'*` of that shape, `|det S'| = |det S|`. -/
theorem abs_det_adjoint_eq_abs_det {L O : E →ₗ[ℝ] F} {S : E →ₗ[ℝ] E}
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric) (hL : L = O ∘ₗ S)
    {O' : E →ₗ[ℝ] F} {S' : E →ₗ[ℝ] E} (hO' : adjoint O' ∘ₗ O' = LinearMap.id)
    (hS' : S'.IsSymmetric) (hL' : adjoint L = S' ∘ₗ adjoint O') :
    |LinearMap.det S'| = |LinearMap.det S| := by
  refine abs_det_eq_abs_det_of_polar_ge (L := adjoint L) hO' hS' hL' hO hS ?_
  rw [hL, adjoint_comp, hS.adjoint_eq]

end General

section Matrix

variable {m n : ℕ}

/-- For the real matrix `A`, `det (L* ∘ L) = det (Aᵀ * A)` for `L` the map of `A` on Euclidean
space. -/
theorem det_adjoint_comp_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.det (adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) = (Aᵀ * A).det := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  simp only [toEuclideanLin_eq_toLin_orthonormal]
  rw [← Matrix.toLin_mul, LinearMap.det_toLin]

/-- **Jacobian in coordinates** (Evans–Gariepy, Theorem 3.7, p. 112), case `n ≤ m`. If
`L : ℝⁿ → ℝᵐ` is the map of the matrix `A` and `L = O ∘ S` is any polar decomposition, then
`|det S|² = ∑_λ (det (A.submatrix λ _root_.id))²`, the sum over strictly increasing
`λ : Fin n → Fin m` (the book's `Λ(m, n)`). -/
theorem abs_det_sq_eq_sum_sq_of_polar_le (A : Matrix (Fin m) (Fin n) ℝ)
    {O : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    {S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric)
    (hL : toEuclideanLin A = O ∘ₗ S) :
    |LinearMap.det S| ^ 2 = ∑ e ∈ (Finset.univ : Finset (Fin n → Fin m)).filter StrictMono,
      (A.submatrix e _root_.id).det ^ 2 := by
  rw [abs_det_sq_eq_det_adjoint_comp _ O S hO hS hL, det_adjoint_comp_toEuclideanLin,
    det_transpose_mul_self_eq_sum_sq]

/-- **Jacobian in coordinates**, case `n ≥ m`: for `L = S ∘ O*` any polar decomposition of the map
of `A`, `|det S|² = det (A Aᵀ) = ∑_λ (det (Aᵀ.submatrix λ id))²`, the sum over strictly
increasing `λ : Fin m → Fin n`. -/
theorem abs_det_sq_eq_sum_sq_of_polar_ge (A : Matrix (Fin m) (Fin n) ℝ)
    {O : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {S : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hO : adjoint O ∘ₗ O = LinearMap.id) (hS : S.IsSymmetric)
    (hL : toEuclideanLin A = S ∘ₗ adjoint O) :
    |LinearMap.det S| ^ 2 = ∑ e ∈ (Finset.univ : Finset (Fin m → Fin n)).filter StrictMono,
      (Aᵀ.submatrix e _root_.id).det ^ 2 := by
  rw [abs_det_sq_eq_det_comp_adjoint _ O S hO hS hL, ← det_transpose_mul_self_eq_sum_sq,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  simp only [toEuclideanLin_eq_toLin_orthonormal]
  rw [← Matrix.toLin_mul, LinearMap.det_toLin, transpose_transpose]

end Matrix

end AnalysisBase.Lp
