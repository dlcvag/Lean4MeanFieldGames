/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.LegendreCharacterization

/-!
# Challenge: the characterization of the Legendre transform

Targets from `AnalysisBase.Convex.LegendreCharacterization` and the modules it imports, for
Appendix C of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`appendix-L-characterization.tex`), which follows Artstein-Avidan and Milman: Lemmas C.2, C.3,
C.4 and C.6, Proposition C.5, the fundamental theorem of affine geometry (Lemma C.9), and
Theorem C.1. Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Matrix
open scoped Affine

namespace AnalysisBase.Convex

/-- **Lemma C.2 (first identity)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 61–68):
For any family `{f_α}` in `CvxClass n`, `T (ˇinf_α f_α) = sup_α T(f_α)`. -/
theorem orderReversingInvolution_convexEnvelopeInf {n : ℕ} {ι : Type*}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {f : ι → EuclideanSpace ℝ (Fin n) → EReal} (hf : ∀ α, f α ∈ CvxClass n) :
    T (convexEnvelopeInf f) = fun x => ⨆ α, T (f α) x := by
  sorry

/-- **Lemma C.2 (second identity)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 61–68):
For any family `{f_α}` in `CvxClass n`, `ˇinf_α T(f_α) = T (sup_α f_α)`. -/
theorem orderReversingInvolution_iSup {n : ℕ} {ι : Type*}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {f : ι → EuclideanSpace ℝ (Fin n) → EReal} (hf : ∀ α, f α ∈ CvxClass n) :
    convexEnvelopeInf (fun α => T (f α)) = T (fun x => ⨆ α, f α x) := by
  sorry

/-- **Lemma C.6 (delta to affine)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 186–188):
`T` maps every delta-type function `deltaFn z c` to an affine function `affineFn a s`. -/
theorem orderReversingInvolution_deltaFn_exists_affineFn {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∃ a : EuclideanSpace ℝ (Fin n), ∃ s : ℝ, T (deltaFn z c) = affineFn a s := by
  sorry

/-- **Lemma C.6 (affine to delta)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 186–188):
`T` maps every affine function `affineFn a s` to a delta-type function `deltaFn z c`. -/
theorem orderReversingInvolution_affineFn_exists_deltaFn {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ∃ z : EuclideanSpace ℝ (Fin n), ∃ c : ℝ, T (affineFn a s) = deltaFn z c := by
  sorry

/-- **Fundamental Theorem of Affine Geometry** (general finite-dimensional real vector space form
of Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma C.9,
`appendix-L-characterization.tex`, lines 301–308):

Let `V` be a finite-dimensional real vector space with `2 ≤ Module.finrank ℝ V`. If `G : V → V` is
injective and maps every straight line onto a straight line, then `G` agrees with an affine
equivalence `A : V ≃ᵃ[ℝ] V`. -/
theorem exists_affineEquiv_of_injective_image_line
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V)
    {G : V → V} (hG_inj : Function.Injective G)
    (hG_line : ∀ x y : V, x ≠ y → ∃ a b : V, a ≠ b ∧
      G '' (line[ℝ, x, y] : Set V) = (line[ℝ, a, b] : Set V)) :
    ∃ A : V ≃ᵃ[ℝ] V, ∀ x : V, G x = A x := by
  sorry

/-- **Lemma C.9** (`AffineEquiv` form; Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 301–308):

For `m ≥ 2`, an injective map `G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` that maps
every straight line onto a straight line agrees with an `AffineEquiv`. -/
theorem exists_affineEquiv_euclidean_of_injective_image_line
    {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hG_inj : Function.Injective G)
    (hG_line : ∀ x y : EuclideanSpace ℝ (Fin m), x ≠ y →
      ∃ a b : EuclideanSpace ℝ (Fin m), a ≠ b ∧
        G '' (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin m))) =
          (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ A : EuclideanSpace ℝ (Fin m) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m), ∀ x, G x = A x := by
  sorry

/-- **Lemma C.9** (matrix form; Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 301–308):

For `m ≥ 2`, an injective map `G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` that maps
every straight line onto a straight line has the form `G(x) = G(0) + B x` for an invertible
`m × m` real matrix `B` (`IsUnit B.det`). -/
theorem exists_isUnit_matrix_of_injective_image_line
    {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hG_inj : Function.Injective G)
    (hG_line : ∀ x y : EuclideanSpace ℝ (Fin m), x ≠ y →
      ∃ a b : EuclideanSpace ℝ (Fin m), a ≠ b ∧
        G '' (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin m))) =
          (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, IsUnit B.det ∧
      ∀ x : EuclideanSpace ℝ (Fin m),
        G x = G 0 + (EuclideanSpace.equiv (Fin m) ℝ).symm
          (B.mulVec (EuclideanSpace.equiv (Fin m) ℝ x)) := by
  sorry

/-- **Proposition C.5** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 179–182):
For `1 ≤ n` and any order-reversing involution `T` on `CvxClass n`, there exist `c₀ : ℝ`,
`c₁ > 0`, an invertible `n × n` matrix `B`, and `v₀, v₁ : EuclideanSpace ℝ (Fin n)` such that
`T (deltaFn z c) x = (⟪B z + v₁, x⟫ + ⟪v₀, z⟫ - c₁ * c + c₀ : ℝ)`. -/
theorem orderReversingInvolution_deltaFn_affine_rep {n : ℕ} (hn : 1 ≤ n)
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) :
    ∃ (c₀ c₁ : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin n)),
      0 < c₁ ∧ IsUnit B.det ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        T (deltaFn z c) x =
          ((inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀ : ℝ) : EReal) := by
  sorry

/-- **Lemma C.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 104–114):
If `T (deltaFn z c) x = ⟪B z + v₁, x⟫ + ⟪v₀, z⟫ - c₁ c + c₀` with `c₁ > 0` and `B` invertible,
then for every `φ ∈ CvxClass n`,
`(T φ) x = c₁ * φ^*(c₁⁻¹ Bᵀ x + c₁⁻¹ v₀) + ⟪v₁, x⟫ + c₀`. -/
theorem orderReversingInvolution_of_deltaFn_rep {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {c₀ c₁ : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {v₀ v₁ : EuclideanSpace ℝ (Fin n)}
    (hc₁ : 0 < c₁) (_hB : IsUnit B.det)
    (hrep : ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      T (deltaFn z c) x =
        ((inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀ : ℝ) : EReal))
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n)
    (x : EuclideanSpace ℝ (Fin n)) :
    T φ x = (c₁ : EReal) *
        euclideanLegendre φ (matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀) +
        ((inner ℝ v₁ x + c₀ : ℝ) : EReal) := by
  sorry

/-- **Lemma C.4** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 133–143):
If `T (deltaFn z c) x = ⟪B z + v₁, x⟫ + ⟪v₀, z⟫ - c₁ c + c₀` with `c₁ > 0` and `B` invertible,
then `B` is symmetric (`Bᵀ = B`), `c₁ = 1`, `v₀ = v₁`, and
`(T φ) x = φ^*(B x + v₀) + ⟪v₀, x⟫ + c₀` for all `φ ∈ CvxClass n`. -/
theorem orderReversingInvolution_symm_of_deltaFn_rep {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {c₀ c₁ : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {v₀ v₁ : EuclideanSpace ℝ (Fin n)}
    (hc₁ : 0 < c₁) (hB : IsUnit B.det)
    (hrep : ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      T (deltaFn z c) x =
        ((inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀ : ℝ) : EReal)) :
    Bᵀ = B ∧ c₁ = 1 ∧ v₀ = v₁ ∧
      ∀ {φ : EuclideanSpace ℝ (Fin n) → EReal}, φ ∈ CvxClass n →
        ∀ x : EuclideanSpace ℝ (Fin n),
          T φ x = euclideanLegendre φ (matMulVec B x + v₀) +
            ((inner ℝ v₀ x + c₀ : ℝ) : EReal) := by
  sorry

/-- **Theorem C.1 (Artstein-Avidan–Milman)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `appendix-L-characterization.tex`, lines 37–47):
For `1 ≤ n`, if `T` is an order-reversing involution on `CvxClass n`, then there exist `c₀ : ℝ`,
`v₀ : EuclideanSpace ℝ (Fin n)`, and an invertible symmetric `n × n` real matrix `B` such that
`(T φ) x = φ^*(B x + v₀) + ⟪v₀, x⟫ + c₀` for all `φ ∈ CvxClass n` and all `x`. -/
theorem orderReversingInvolution_eq_legendre_transform {n : ℕ} (hn : 1 ≤ n)
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) :
    ∃ (c₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ),
      IsUnit B.det ∧ Bᵀ = B ∧
      ∀ {φ : EuclideanSpace ℝ (Fin n) → EReal}, φ ∈ CvxClass n →
        ∀ x : EuclideanSpace ℝ (Fin n),
          T φ x = euclideanLegendre φ (matMulVec B x + v₀) +
            ((inner ℝ v₀ x + c₀ : ℝ) : EReal) := by
  sorry

end AnalysisBase.Convex
