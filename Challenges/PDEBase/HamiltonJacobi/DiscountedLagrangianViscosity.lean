/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.DiscountedLagrangianValue
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: the discounted Lagrangian value function solves the static equation

Targets from `PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity`, for Theorem 2.18 and
Remark 2.19 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter2-HJ.tex`, lines 647–685). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Metric
open PDEBase.Control

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Subsolution half of Theorem 2.18** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 647–668; following Theorem 2.11 subsolution test at
lines 380–411): for `λ > 0` and `H` bounded/uniformly continuous on `ℝⁿ × B(0, R)`, convex and
uniformly superlinear in `p`, `u = discountedLagrangianValue (lagrangianOfHamiltonian H) lam` is
a static viscosity subsolution of `λ u + H(x, Du) = 0` in `ℝⁿ` (omitting `H ∈ C²`). -/
theorem discountedLagrangianValue_isStaticViscositySubsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p)
      (discountedLagrangianValue (lagrangianOfHamiltonian H) lam) := by
  sorry

/-- **Supersolution half of Theorem 2.18** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 647–668; following Theorem 2.11 supersolution test at
lines 412–459 with `CauchyValueViscosity.lean`'s uniform superlinearity and `L¹`-FTC estimates):
`discountedLagrangianValue (lagrangianOfHamiltonian H) lam` is a static viscosity supersolution
of `λ u + H(x, Du) = 0` in `ℝⁿ`. -/
theorem discountedLagrangianValue_isStaticViscositySupersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsStaticViscositySupersolution Set.univ (fun x r p => lam * r + H x p)
      (discountedLagrangianValue (lagrangianOfHamiltonian H) lam) := by
  sorry

/-- **Theorem 2.18** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`,
lines 647–665): for `λ > 0` and `H : ℝⁿ × ℝⁿ → ℝ` bounded and uniformly continuous on
`ℝⁿ × B(0, R)` for each `R > 0`, convex in `p`, and uniformly superlinear in `p`, the discounted
Lagrangian value function `u(x) = inf_ω ∫₀^∞ e^{-λ s} L(path x 0 ω s, -ω s) ds`
(`L = lagrangianOfHamiltonian H`) is a static viscosity solution of `λ u + H(x, Du) = 0` in `ℝⁿ`.

The book's additional hypothesis `H ∈ C²` is not used and is omitted, making the formal theorem
stronger. -/
theorem discountedLagrangianValue_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p)
      (PDEBase.Control.discountedLagrangianValue (lagrangianOfHamiltonian H) lam) := by
  sorry

end PDEBase.HamiltonJacobi
