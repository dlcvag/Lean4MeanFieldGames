/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicHamiltonian

/-!
# Challenge: a quasi-periodic Hamiltonian

Targets from `PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian`, for Example 5.4 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-almostperiodic.tex`,
lines 105–123). Each statement is the proved one, with `sorry` for its proof.
-/

open BoundedContinuousFunction Filter Metric Set Topology

namespace PDEBase.HamiltonJacobi

/-- **Example 5.4, almost periodicity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 115–123):

In dimension `1`, `H(y, p) = ‖p‖ - (2 - cos y - cos(√2 y))` is almost periodic in `y`. -/
theorem example_quasiperiodic_isAlmostPeriodicInSpace :
    IsAlmostPeriodicInSpace
      (fun y p : EuclideanSpace ℝ (Fin 1) =>
        ‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))) := by
  sorry

/-- **Example 5.4, uniform coercivity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 106–123):

In dimension `1`, `H(y, p) = ‖p‖ - (2 - cos y - cos(√2 y))` tends to `+∞` as `‖p‖ → ∞`, uniformly
in `y ∈ ℝ`. -/
theorem example_quasiperiodic_coercive :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin 1) =>
        ⨅ y : EuclideanSpace ℝ (Fin 1),
          (‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))))
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  sorry

end PDEBase.HamiltonJacobi
