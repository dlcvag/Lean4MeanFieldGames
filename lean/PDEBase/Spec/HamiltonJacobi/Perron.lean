/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Specification: the Perron family and its supremum for the Cauchy problem

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.34 (`chapter1-HJ.tex`,
lines 1705–1712).

## Main definitions

* `PDEBase.HamiltonJacobi.perronSubsolutions`
* `PDEBase.HamiltonJacobi.perronSupremum`
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The Perron family of continuous viscosity subsolutions of `∂_t v + H(x, D_x v) = 0` on
`(0, ∞) × ℝ^d` lying between the barriers `u₀(x) - C₀ t` and `u₀(x) + C₀ t`
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.34,
`chapter1-HJ.tex`, lines 1705–1712). -/
def perronSubsolutions {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :=
  {v | ContinuousOn v (Set.Ioi 0 ×ˢ Set.univ) ∧
       (∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
         u₀ z.2 - C₀ * z.1 ≤ v z ∧ v z ≤ u₀ z.2 + C₀ * z.1) ∧
       IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) v}

/-- The Perron supremum of `perronSubsolutions H u₀ C₀`
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.34,
`chapter1-HJ.tex`, lines 1705–1712). -/
def perronSupremum {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ perronSubsolutions H u₀ C₀, v z = r}

end PDEBase.HamiltonJacobi

end
