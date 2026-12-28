/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the Hamiltonian of an optimal control problem

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 2.1 (`chapter2-HJ.tex`, equation
`H optimal control`, lines 150–153). The definition was moved here unchanged from
`PDEBase.Control.ControlHamiltonian` on 10 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.Control.controlHamiltonian`: `H(x, p) = sup_{v ∈ V} (-b(x, v) · p - f(x, v))`.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace PDEBase.Control

/-- **Control Hamiltonian** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, equation `H optimal control`, lines 150–153):
`H(x, p) = sup_{v ∈ V} (-b(x, v) · p - f(x, v))`. -/
noncomputable def controlHamiltonian {n : ℕ} {V : Type*}
    (b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ v : V, (-inner ℝ (b x v) p - f x v)

end PDEBase.Control
