/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib


/-!
# Challenge: touching by C¹ functions on an open set

Targets from `PDEBase.HamiltonJacobi.TouchingOpen`, for Lemma 1.15 of Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*. Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Touching strictly from above on an open set**: for `u` continuous on the open set `Ω` and
differentiable at `x₀ ∈ Ω`, there is a globally `C¹` function `ψ` with `ψ x₀ = u x₀`,
`∇ψ(x₀) = ∇u(x₀)` and `u < ψ` on a punctured neighbourhood of `x₀`. It comes from Theorem 1.8
(`mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`) with `p = ∇u(x₀)`, plus the quadratic
`‖x - x₀‖²` for strictness. -/
theorem exists_contDiff_one_touching_above_of_isOpen {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hd : DifferentiableAt ℝ u x₀) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ ∧ ψ x₀ = u x₀ ∧
      gradient ψ x₀ = gradient u x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, u x < ψ x := by
  sorry

/-- **Touching strictly from above and below at a point of differentiability, on an open set**
(Tran, Lemma 1.15, `chapter1-HJ.tex`, lines 736–741).

Let `Ω ⊆ ℝⁿ` be open, `u` continuous on `Ω` and differentiable at `x₀ ∈ Ω`. Then there are `C¹`
functions `φ` and `ψ` on `ℝⁿ` (so also `C¹(Ω)`) with `φ x₀ = u x₀ = ψ x₀`,
`φ < u < ψ` on a punctured neighbourhood of `x₀`, and
`∇φ(x₀) = ∇u(x₀) = ∇ψ(x₀)`. -/
theorem exists_contDiff_one_touching_strict_of_isOpen {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hd : DifferentiableAt ℝ u x₀) :
    (∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ ∧ φ x₀ = u x₀ ∧
        gradient φ x₀ = gradient u x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, φ x < u x) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ ∧ ψ x₀ = u x₀ ∧
        gradient ψ x₀ = gradient u x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, u x < ψ x := by
  sorry

end PDEBase.HamiltonJacobi

end
