/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: viscosity solutions of static boundary value problems

Definitions only, part of the trusted specification layer: Definition E.1
(`appendix-boundary-value.tex`, lines 35–58) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, its state-constraint, Dirichlet and Neumann cases, and their one-dimensional
forms on `ℝ`. They were moved here unchanged from `PDEBase.HamiltonJacobi.BoundaryViscosity`
(`docs/SPEC_CHANGES.md`, 11 December 2026).

## Main definitions

* `PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution`, `IsBoundaryViscositySupersolution`,
  `IsBoundaryViscositySolution`: Definition E.1 (a), (b), (c).
* `IsStateConstraintViscositySolution`, `IsDirichletViscositySolution`,
  `IsNeumannViscositySolution`: the three boundary conditions of Appendix E.
* The same seven notions on `ℝ`, with `deriv` for the derivative, suffixed `1D`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Definition E.1: General boundary value problems on `ℝⁿ` -/

/-- **Definition E.1(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-boundary-value.tex`, lines 35–44):

Viscosity subsolution of `F(x, u, Du) = 0` in `U`, `B(x, u, Du) = 0` on `∂U`, tested against
globally `C¹` functions `φ : ℝⁿ → ℝ` where `u - φ` attains a strict maximum on `closure U`. -/
def IsBoundaryViscositySubsolution {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (F B : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
    ∀ x₀ ∈ closure U, (∀ y ∈ closure U, y ≠ x₀ → u y - φ y < u x₀ - φ x₀) →
      (x₀ ∈ U → F x₀ (u x₀) (gradient φ x₀) ≤ 0) ∧
      (x₀ ∈ frontier U →
        min (F x₀ (u x₀) (gradient φ x₀)) (B x₀ (u x₀) (gradient φ x₀)) ≤ 0)

/-- **Definition E.1(b)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-boundary-value.tex`, lines 46–53):

Viscosity supersolution of `F(x, u, Du) = 0` in `U`, `B(x, u, Du) = 0` on `∂U`, tested against
globally `C¹` functions `φ : ℝⁿ → ℝ` where `u - φ` attains a strict minimum on `closure U`. -/
def IsBoundaryViscositySupersolution {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (F B : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
    ∀ x₀ ∈ closure U, (∀ y ∈ closure U, y ≠ x₀ → u x₀ - φ x₀ < u y - φ y) →
      (x₀ ∈ U → 0 ≤ F x₀ (u x₀) (gradient φ x₀)) ∧
      (x₀ ∈ frontier U →
        0 ≤ max (F x₀ (u x₀) (gradient φ x₀)) (B x₀ (u x₀) (gradient φ x₀)))

/-- **Definition E.1(c)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-boundary-value.tex`, lines 55–58):

Viscosity solution of the boundary value problem `F(x, u, Du) = 0` in `U`, `B(x, u, Du) = 0`
on `∂U`. -/
def IsBoundaryViscositySolution {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (F B : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsBoundaryViscositySubsolution U F B u ∧ IsBoundaryViscositySupersolution U F B u

/-- **State-constraint viscosity solution** (Tran, `appendix-boundary-value.tex`, lines 76–90):
`F(x, u, Du) ≤ 0` in `U` and `F(x, u, Du) ≥ 0` on `closure U` in the viscosity sense. -/
def IsStateConstraintViscositySolution {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
    ∀ x₀ ∈ U, (∀ y ∈ closure U, y ≠ x₀ → u y - φ y < u x₀ - φ x₀) →
      F x₀ (u x₀) (gradient φ x₀) ≤ 0) ∧
  IsBoundaryViscositySupersolution U F F u

/-- **Dirichlet viscosity solution** (Tran, `appendix-boundary-value.tex`, lines 155–171):
special case of `IsBoundaryViscositySolution` with `B(x, z, p) = z - g(x)`. -/
def IsDirichletViscositySolution {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsBoundaryViscositySolution U F (fun x z _ => z - g x) u

/-- **Neumann viscosity solution** (Tran, `appendix-boundary-value.tex`, lines 239–256):
special case of `IsBoundaryViscositySolution` with `B(x, z, p) = ⟪p, γ(x)⟫ - g(x)`. -/
def IsNeumannViscositySolution {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsBoundaryViscositySolution U F (fun x _ p => inner ℝ p (γ x) - g x) u

/-! ### One-dimensional form and equivalence with `n = 1` -/

/-- One-dimensional viscosity subsolution of `F(x, u, u') = 0` in `U`, `B(x, u, u') = 0` on `∂U`. -/
def IsBoundaryViscositySubsolution1D (U : Set ℝ) (F B : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ →
    ∀ x₀ ∈ closure U, (∀ y ∈ closure U, y ≠ x₀ → u y - φ y < u x₀ - φ x₀) →
      (x₀ ∈ U → F x₀ (u x₀) (deriv φ x₀) ≤ 0) ∧
      (x₀ ∈ frontier U →
        min (F x₀ (u x₀) (deriv φ x₀)) (B x₀ (u x₀) (deriv φ x₀)) ≤ 0)

/-- One-dimensional viscosity supersolution of `F(x, u, u') = 0` in `U`,
`B(x, u, u') = 0` on `∂U`. -/
def IsBoundaryViscositySupersolution1D (U : Set ℝ) (F B : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ →
    ∀ x₀ ∈ closure U, (∀ y ∈ closure U, y ≠ x₀ → u x₀ - φ x₀ < u y - φ y) →
      (x₀ ∈ U → 0 ≤ F x₀ (u x₀) (deriv φ x₀)) ∧
      (x₀ ∈ frontier U →
        0 ≤ max (F x₀ (u x₀) (deriv φ x₀)) (B x₀ (u x₀) (deriv φ x₀)))

/-- One-dimensional viscosity solution of `F(x, u, u') = 0` in `U`, `B(x, u, u') = 0` on `∂U`. -/
def IsBoundaryViscositySolution1D (U : Set ℝ) (F B : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  IsBoundaryViscositySubsolution1D U F B u ∧ IsBoundaryViscositySupersolution1D U F B u

/-- One-dimensional state-constraint viscosity solution. -/
def IsStateConstraintViscositySolution1D (U : Set ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ →
    ∀ x₀ ∈ U, (∀ y ∈ closure U, y ≠ x₀ → u y - φ y < u x₀ - φ x₀) →
      F x₀ (u x₀) (deriv φ x₀) ≤ 0) ∧
  IsBoundaryViscositySupersolution1D U F F u

/-- One-dimensional Dirichlet viscosity solution with boundary datum `g`. -/
def IsDirichletViscositySolution1D (U : Set ℝ) (F : ℝ → ℝ → ℝ → ℝ) (g u : ℝ → ℝ) : Prop :=
  IsBoundaryViscositySolution1D U F (fun x z _ => z - g x) u

/-- One-dimensional Neumann viscosity solution with direction `γ` and datum `g`. -/
def IsNeumannViscositySolution1D (U : Set ℝ) (F : ℝ → ℝ → ℝ → ℝ) (γ g u : ℝ → ℝ) : Prop :=
  IsBoundaryViscositySolution1D U F (fun x _ p => p * γ x - g x) u

end PDEBase.HamiltonJacobi

end
