/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: Hamiltonians almost periodic in the space variable

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 5.3 (`def: almost periodic H`,
`chapter-almostperiodic.tex`, lines 95–102). The definitions were moved here unchanged from
`PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.HamiltonJacobi.translateInSpace`: translates a bounded continuous function on
  `ℝⁿ × closedBall 0 R` in the space variable `y`.
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace`: Definition 5.3.
-/

open BoundedContinuousFunction Filter Metric Set Topology

namespace PDEBase.HamiltonJacobi

/-- The space-translate `(y, p) ↦ h (y + z, p)` of a bounded continuous function `h` on
`ℝⁿ × closedBall 0 R`. -/
noncomputable def translateInSpace {n : ℕ} {R : ℝ}
    (h : (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun q => h (q.1 + z, q.2),
      h.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)⟩
    (2 * ‖h‖) (fun q₁ q₂ => by
      dsimp only [ContinuousMap.coe_mk]
      calc dist (h (q₁.1 + z, q₁.2)) (h (q₂.1 + z, q₂.2))
          ≤ ‖h (q₁.1 + z, q₁.2)‖ + ‖h (q₂.1 + z, q₂.2)‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖h‖ + ‖h‖ := add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _)
        _ = 2 * ‖h‖ := (two_mul _).symm)

/-- **Definition 5.3** (`def: almost periodic H`, Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 95–102):

A Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` is *almost periodic in the space variable `y`* if for every
`R > 0`, its restriction to `ℝⁿ × closedBall 0 R` is bounded and uniformly continuous, and the
family of space-translates `{H(· + z, ·) | z ∈ ℝⁿ}` is relatively compact in the uniform norm on
`ℝⁿ × closedBall 0 R`. -/
def IsAlmostPeriodicInSpace {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ h : (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ,
      (∀ y p, h (y, p) = H y p.1) ∧
      UniformContinuous h ∧
      IsCompact (closure (Set.range (translateInSpace h)))

end PDEBase.HamiltonJacobi
