/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.LegendreCharacterizationLemmas

/-!
# Artstein-Avidan–Milman Characterization of the Legendre Transform

This file formalizes **Theorem C.1** (`appendix-L-characterization.tex`, lines 37–47) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (following Artstein-Avidan and
Milman): for `1 ≤ n`, every order-reversing involution `T` on `CvxClass n` is the Legendre
transform up to a symmetric invertible linear transformation and affine shifts.

## Main result

* `AnalysisBase.Convex.orderReversingInvolution_eq_legendre_transform`: Theorem C.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace AnalysisBase.Convex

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
  obtain ⟨c₀, c₁, B, v₀, v₁, hc₁, hB, hrep⟩ := orderReversingInvolution_deltaFn_affine_rep hn hT
  obtain ⟨hB_symm, _, _, hformula⟩ :=
    orderReversingInvolution_symm_of_deltaFn_rep hT hc₁ hB hrep
  exact ⟨c₀, v₀, B, hB, hB_symm, hformula⟩

end AnalysisBase.Convex
