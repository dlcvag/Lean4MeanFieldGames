/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.CauchyValue
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: the value function of the Cauchy problem is a viscosity solution

Targets from `PDEBase.HamiltonJacobi.CauchyValueViscosity`, for Theorem 2.25 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 816–820). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Subsolution half of Theorem 2.25** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 816–820; proof `appendix-HJ-problems.tex`, lines 526–550):
For `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`, convex and uniformly
superlinear in `p`, and bounded `u₀`, `(t, x) ↦ cauchyValue (lagrangianOfHamiltonian H) u₀ x t` is
a viscosity subsolution of `∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem cauchyValue_isViscositySubsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ z, |u₀ z| ≤ M₀) :
    IsViscositySubsolution (Set.Ioi (0 : ℝ))
      (fun _ x D => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ p.2 p.1) := by
  sorry

/-- **Supersolution half of Theorem 2.25** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 816–820; proof `appendix-HJ-problems.tex`, lines 552–603):
Under the same hypotheses on `H` and `u₀`, `(t, x) ↦ cauchyValue (lagrangianOfHamiltonian H) u₀ x t`
is a viscosity supersolution of `∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem cauchyValue_isViscositySupersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ z, |u₀ z| ≤ M₀) :
    IsViscositySupersolution (Set.Ioi (0 : ℝ))
      (fun _ x D => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ p.2 p.1) := by
  sorry

/-- **Theorem 2.25** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 816–820; proof `appendix-HJ-problems.tex`, lines 522–603):
For a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous on `ℝⁿ × B(0, R)`
for every `R > 0`, convex in `p`, and uniformly superlinear in `p`, and a bounded initial datum
`u₀ : ℝⁿ → ℝ`, the Cauchy value function `(t, x) ↦ cauchyValue (lagrangianOfHamiltonian H) u₀ x t`
is a viscosity solution of `∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝⁿ` satisfying
`cauchyValue (lagrangianOfHamiltonian H) u₀ x 0 = u₀ x`. -/
theorem cauchyValue_isViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ z, |u₀ z| ≤ M₀) :
    IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ x D => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ p.2 p.1) ∧
    ∀ x, PDEBase.Control.cauchyValue (lagrangianOfHamiltonian H) u₀ x 0 = u₀ x := by
  sorry

end PDEBase.HamiltonJacobi

end
