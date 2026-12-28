/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: the distance to the boundary solves the eikonal equation

Targets from `PDEBase.HamiltonJacobi.EikonalDistance`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Exercise 8 (distance to the boundary solves the eikonal equation)** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `Exercise Eikonal`, `chapter1-HJ.tex`, lines 601–611):

For any open set `U ⊆ ℝⁿ` with nonempty boundary `frontier U`, `u x = Metric.infDist x (frontier U)`
is globally `1`-Lipschitz, vanishes on `frontier U`, and is a static viscosity solution of
`‖Du‖ - 1 = 0` in `U`. -/
theorem infDist_frontier_isStaticViscositySolution_eikonal {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hfr_ne : (frontier U).Nonempty) :
    LipschitzWith 1 (fun x => Metric.infDist x (frontier U)) ∧
      (∀ x ∈ frontier U, Metric.infDist x (frontier U) = 0) ∧
      IsStaticViscositySolution U (fun _ _ p => ‖p‖ - 1)
        (fun x => Metric.infDist x (frontier U)) := by
  sorry

/-- **Exercise 8 (bounded open nonempty domain in `ℝⁿ`, `n > 0`)** (Tran, `Exercise Eikonal`,
`chapter1-HJ.tex`, lines 601–611):

For `n > 0` and any bounded open nonempty set `U ⊆ ℝⁿ`, `frontier U` is nonempty and
`u(x) = Metric.infDist x (frontier U)` is `1`-Lipschitz, vanishes on `frontier U`, and is a
static viscosity solution of `‖Du‖ - 1 = 0` in `U`. -/
theorem infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) :
    LipschitzWith 1 (fun x => Metric.infDist x (frontier U)) ∧
      (∀ x ∈ frontier U, Metric.infDist x (frontier U) = 0) ∧
      IsStaticViscositySolution U (fun _ _ p => ‖p‖ - 1)
        (fun x => Metric.infDist x (frontier U)) := by
  sorry

end PDEBase.HamiltonJacobi

end
