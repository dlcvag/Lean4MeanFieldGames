/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians

/-!
# Challenge: a game with a value

Targets from `PDEBase.HamiltonJacobi.TerminalViscosity`, for Example 3.7 (`chapter3-HJ.tex`, lines
233–245) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Example 3.7 (lower Isaacs Hamiltonian)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Example 3.7, `chapter3-HJ.tex`, lines 233–245): for `n = 2`,
`A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, and `h = 0`, the lower Isaacs Hamiltonian is
`H⁻(x, p) = |p₁| - |p₂|`. -/
theorem example3_7_lowerIsaacsHamiltonian
    (x p : EuclideanSpace ℝ (Fin 2)) :
    lowerIsaacsHamiltonian
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (a b : Set.Icc (-1 : ℝ) 1) =>
        WithLp.toLp 2 ![a.1, b.1])
      (fun _ _ _ => (0 : ℝ)) x p = |p 0| - |p 1| := by
  sorry

/-- **Example 3.7 (upper Isaacs Hamiltonian)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Example 3.7, `chapter3-HJ.tex`, lines 233–245): for `n = 2`,
`A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, and `h = 0`, the upper Isaacs Hamiltonian is
`H⁺(x, p) = |p₁| - |p₂|`. -/
theorem example3_7_upperIsaacsHamiltonian
    (x p : EuclideanSpace ℝ (Fin 2)) :
    upperIsaacsHamiltonian
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (a b : Set.Icc (-1 : ℝ) 1) =>
        WithLp.toLp 2 ![a.1, b.1])
      (fun _ _ _ => (0 : ℝ)) x p = |p 0| - |p 1| := by
  sorry

/-- **Example 3.7 (minimax condition)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Example 3.7, `chapter3-HJ.tex`, lines 233–245): the two-player
zero-sum differential game with `n = 2`, `A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, and `h = 0`
satisfies the minimax condition `H⁻ = H⁺`. -/
theorem example3_7_minimaxCondition :
    IsaacsMinimaxCondition
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (a b : Set.Icc (-1 : ℝ) 1) =>
        WithLp.toLp 2 ![a.1, b.1])
      (fun _ _ _ => (0 : ℝ)) := by
  sorry

end PDEBase.HamiltonJacobi

end
