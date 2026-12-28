/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Specification: the Legendre transform of a Hamiltonian in its second variable

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 2.13 (`chapter2-HJ.tex`,
lines 488–493). The definition was moved here unchanged from
`PDEBase.HamiltonJacobi.LagrangianOfHamiltonian` on 10 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`: `L(x, v) = sup_p (p · v - H(x, p))`.
-/

open Filter Metric Set Topology AnalysisBase.Convex
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Definition 2.13** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 488–493):
The real-valued Legendre transform `L(x, v) = sup_p (p · v - H(x, p))` of a parameter-dependent
Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ`, defined via `AnalysisBase.Convex.conjugate`. -/
noncomputable def lagrangianOfHamiltonian {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (AnalysisBase.Convex.conjugate (fun p => (H x p : EReal)) (innerSL ℝ v)).toReal

end PDEBase.HamiltonJacobi
