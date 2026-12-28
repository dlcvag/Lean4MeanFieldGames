/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.BoundaryViscosity

/-!
# Challenge: viscosity solutions of boundary value problems, and the examples of Appendix E

Targets from `PDEBase.HamiltonJacobi.BoundaryViscosity`, for Appendix E of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`appendix-boundary-value.tex`): the
agreement of Definition E.1 in dimension one with its form on `ℝ`, and Examples E.2, E.4 and E.6.
Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Equivalence between Definition E.1 in dimension `n = 1` (`EuclideanSpace ℝ (Fin 1)`) and the
one-dimensional definition on `ℝ` using `deriv`. -/
theorem isBoundaryViscositySolution_one_iff
    (U : Set ℝ) (F B : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsBoundaryViscositySolution
      ((fun t : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => t)) '' U)
      (fun x z p => F (x 0) z (p 0))
      (fun x z p => B (x 0) z (p 0))
      (fun x => u (x 0)) ↔
    IsBoundaryViscositySolution1D U F B u := by
  sorry

/-- **Example E.2(a)** (Tran, `appendix-boundary-value.tex`, lines 104–107):
The zero function solves `v(x) + |v'(x) - 1| - 1 = 0` classically in `(-1, 1)`. -/
theorem example_E2_zero_solves_interior :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (0 : ℝ) + |deriv (fun _ : ℝ => (0 : ℝ)) x - 1| - 1 = 0 := by
  sorry

/-- **Example E.2(b)** (Tran, `appendix-boundary-value.tex`, lines 108–114):
The zero function is not a viscosity solution of the state-constraint problem
`u + |u' - 1| - 1` on `(-1, 1)`, tested by `φ(x) = x - 1` at `x₀ = 1`. -/
theorem example_E2_zero_not_stateConstraint :
    ¬ IsStateConstraintViscositySolution1D (Set.Ioo (-1 : ℝ) 1)
      (fun _ z p => z + |p - 1| - 1) (fun _ => 0) := by
  sorry

/-- **Example E.2(c)** (Tran, `appendix-boundary-value.tex`, lines 115–128):
`u(x) = exp (x - 1)` is a viscosity solution of the state-constraint problem
`u + |u' - 1| - 1` on `(-1, 1)` (verifying both interior points and both endpoints `1` and `-1`). -/
theorem example_E2_exp_isStateConstraint :
    IsStateConstraintViscositySolution1D (Set.Ioo (-1 : ℝ) 1)
      (fun _ z p => z + |p - 1| - 1) (fun x => Real.exp (x - 1)) := by
  sorry

/-- **Example E.4(a)** (Tran, `appendix-boundary-value.tex`, lines 180–187):
The Dirichlet problem `u'(x) - 1 = 0` in `(0, 1)` with `u(0) = u(1) = 0` has no classical
solution. -/
theorem example_E4_no_classical_solution :
    ¬ ∃ u : ℝ → ℝ, ContinuousOn u (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x ∧ deriv u x - 1 = 0) ∧
      u 0 = 0 ∧ u 1 = 0 := by
  sorry

/-- **Example E.4(b)** (Tran, `appendix-boundary-value.tex`, lines 188–201):
`u(x) = x` is a Dirichlet viscosity solution of `u'(x) - 1 = 0` on `(0, 1)` with zero boundary
datum. -/
theorem example_E4_id_isDirichletViscositySolution :
    IsDirichletViscositySolution1D (Set.Ioo (0 : ℝ) 1)
      (fun _ _ p => p - 1) (fun _ => 0) (fun x => x) := by
  sorry

/-- **Example E.6(a)** (Tran, `appendix-boundary-value.tex`, line 281):
For `u(x) = x + exp (-x)`, `u'(1) = 1 - exp (-1) ≠ 0`, so the Neumann condition fails classically
at `x₀ = 1`. -/
theorem example_E6_deriv_one_ne_zero :
    deriv (fun x : ℝ => x + Real.exp (-x)) 1 ≠ 0 := by
  sorry

/-- **Example E.6(b)** (Tran, `appendix-boundary-value.tex`, lines 259–290):
`u(x) = x + exp (-x)` is a viscosity solution of the Neumann problem `u + u' - x - 1 = 0` on
`(0, 1)` with outer normal `γ(x) = 2x - 1` (`γ(0) = -1`, `γ(1) = 1`) and zero Neumann datum. -/
theorem example_E6_isNeumannViscositySolution :
    IsNeumannViscositySolution1D (Set.Ioo (0 : ℝ) 1)
      (fun x z p => z + p - x - 1) (fun x => 2 * x - 1) (fun _ => 0)
      (fun x => x + Real.exp (-x)) := by
  sorry

end PDEBase.HamiltonJacobi

end
