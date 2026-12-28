/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the lower and upper Hamiltonians of a differential game

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 3.1 (`chapter3-HJ.tex`, lines 145–151
and Definition 3.5, lines 207–213). The two
Hamiltonians were moved here unchanged from `PDEBase.HamiltonJacobi.IsaacsHamiltonians` on 10
December 2026 (`docs/SPEC_CHANGES.md`), and the minimax
condition was moved unchanged from `PDEBase.HamiltonJacobi.TerminalViscosity` the same day.

## Main definitions

* `PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian`:
  `H⁻(x, p) = sup_a inf_b (f(x, a, b) · p + h(x, a, b))`.
* `PDEBase.HamiltonJacobi.upperIsaacsHamiltonian`:
  `H⁺(x, p) = inf_b sup_a (f(x, a, b) · p + h(x, a, b))`.
* `PDEBase.HamiltonJacobi.IsaacsMinimaxCondition`: `H⁻ = H⁺` (Definition 3.5).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The **lower Isaacs Hamiltonian** of a two-player zero-sum differential game
(`chapter3-HJ.tex`, line 148):
`H⁻(x, p) = sup_{a ∈ A} inf_{b ∈ B} (⟪f(x, a, b), p⟫ + h(x, a, b))`. -/
def lowerIsaacsHamiltonian {n : ℕ} {A B : Type*}
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ a : A, ⨅ b : B, (inner ℝ (f x a b) p + h x a b)

/-- The **upper Isaacs Hamiltonian** of a two-player zero-sum differential game
(`chapter3-HJ.tex`, line 149):
`H⁺(x, p) = inf_{b ∈ B} sup_{a ∈ A} (⟪f(x, a, b), p⟫ + h(x, a, b))`. -/
def upperIsaacsHamiltonian {n : ℕ} {A B : Type*}
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ b : B, ⨆ a : A, (inner ℝ (f x a b) p + h x a b)

/-- **Minimax condition (Isaacs condition)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Definition 3.5, `chapter3-HJ.tex`, lines 207–213): a two-player
zero-sum differential game with dynamics `f` and running payoff `h` satisfies the minimax
condition if its lower and upper Isaacs Hamiltonians coincide everywhere, `H⁻(x, p) = H⁺(x, p)`. -/
def IsaacsMinimaxCondition {n : ℕ} {A B : Type*}
    (f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → A → B → ℝ) : Prop :=
  ∀ x p : EuclideanSpace ℝ (Fin n),
    lowerIsaacsHamiltonian f h x p = upperIsaacsHamiltonian f h x p

end PDEBase.HamiltonJacobi

end
