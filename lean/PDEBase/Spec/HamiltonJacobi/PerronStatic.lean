/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Specification: the Perron family and its supremum for the static equation

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.30 (`chapter1-HJ.tex`,
lines 1519–1527).

## Main definitions

* `PDEBase.HamiltonJacobi.perronStaticSubsolutions`
* `PDEBase.HamiltonJacobi.perronStaticSupremum`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Admissible subsolutions for static Perron's method** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Theorem 1.30, `chapter1-HJ.tex`, lines 1522–1525):
the set of functions `v : ℝⁿ → ℝ` satisfying `-C₀ ≤ v ≤ C₀`, `LipschitzWith C₁ v` (formalizing
`‖Dv‖_{L^∞(ℝⁿ)} ≤ C₁`), and `IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) v`. -/
def perronStaticSubsolutions {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (C₀ : ℝ) (C₁ : ℝ≥0) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {v | (∀ x, -C₀ ≤ v x ∧ v x ≤ C₀) ∧
       LipschitzWith C₁ v ∧
       IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) v}

/-- **Perron supremum for the static equation** (Tran, Theorem 1.30, `chapter1-HJ.tex`,
lines 1522–1525):
`u(x) = sup {v(x) | v ∈ perronStaticSubsolutions H C₀ C₁}`. -/
def perronStaticSupremum {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (C₀ : ℝ) (C₁ : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' perronStaticSubsolutions H C₀ C₁)

end PDEBase.HamiltonJacobi

end
