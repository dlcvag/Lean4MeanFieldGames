/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.BoundaryViscosity
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Challenge: representation formulas for the state-constraint and Dirichlet problems

Targets for Theorems E.3 and E.5 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`appendix-boundary-value.tex`, lines 133–148 and 209–230): for
`F(x, z, p) = z + H(x, p)` with `H` of class `C¹`, convex and uniformly superlinear in `p`, on a
bounded domain `U` with smooth boundary, the viscosity solution of the state-constraint problem
and of the Dirichlet problem exists, and is given by an infimum of discounted actions along
absolutely continuous paths that stay in `closure U`. The book states both theorems without
proof. The statements are open targets, with `sorry` for their proofs.

A bounded domain with smooth boundary is written with a defining function: `U = {ρ < 0}` with
`ρ` smooth and `Dρ ≠ 0` where `ρ = 0`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem E.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm:HJ-state-constraint`, `appendix-boundary-value.tex`, lines 133–148): let `U` be a nonempty
bounded open set with smooth boundary, and `H` of class `C¹` on `closure U × ℝⁿ`, convex in `p`
on `closure U` and uniformly superlinear there, with Legendre transform `L`. The
state-constraint problem `u + H(x, Du) ≤ 0` in `U`, `u + H(x, Du) ≥ 0` on `closure U`, has a
viscosity solution continuous on `closure U`, and every such solution `u` satisfies, for
`x ∈ closure U`, `u(x) = inf ∫₀^∞ e^{-s} L(γ(s), -γ'(s)) ds` over absolutely continuous paths
`γ` with `γ(0) = x` and `γ([0, ∞)) ⊆ closure U`. -/
theorem stateConstraint_isGLB_discountedAction {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) ∧
      IsStateConstraintViscositySolution U (fun x z p => z + H x p) u) ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) →
      IsStateConstraintViscositySolution U (fun x z p => z + H x p) u →
      ∀ x ∈ closure U,
        IsGLB {A | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
            (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
            (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
            IntegrableOn (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
              (Ici 0) ∧
            A = ∫ s in Ici (0 : ℝ),
              Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)}
          (u x) := by
  sorry

/-- **Theorem E.5** (Tran, label `thm:HJ-Dirichlet`, `appendix-boundary-value.tex`,
lines 209–230): under the hypotheses of Theorem E.3, with `g` continuous on `∂U`, the Dirichlet
problem `u + H(x, Du) = 0` in `U`, `u = g` on `∂U` (in the viscosity sense of Definition E.1),
has a viscosity solution continuous on `closure U`, and every such solution `u` satisfies, for
`x ∈ U`, `u(x) = inf (∫₀^τ e^{-s} L(γ(s), -γ'(s)) ds + e^{-τ} g(γ(τ)))` over absolutely
continuous paths `γ` with `γ(0) = x` and values in `closure U`, where `τ` is the first time
`t > 0` with `γ(t) ∈ ∂U`; for a path that never reaches `∂U`, `τ = ∞` and the cost is
`∫₀^∞ e^{-s} L(γ(s), -γ'(s)) ds`. -/
theorem dirichlet_isGLB_discountedAction {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier U)) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) ∧
      IsDirichletViscositySolution U (fun x z p => z + H x p) g u) ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) →
      IsDirichletViscositySolution U (fun x z p => z + H x p) g u →
      ∀ x ∈ U,
        IsGLB {A | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
            (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
            (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
            (({t | 0 < t ∧ γ t ∈ frontier U}.Nonempty ∧
              IntervalIntegrable
                (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
                volume 0 (sInf {t | 0 < t ∧ γ t ∈ frontier U}) ∧
              A = (∫ s in (0 : ℝ)..sInf {t | 0 < t ∧ γ t ∈ frontier U},
                  Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
                Real.exp (-sInf {t | 0 < t ∧ γ t ∈ frontier U}) *
                  g (γ (sInf {t | 0 < t ∧ γ t ∈ frontier U}))) ∨
            ({t | 0 < t ∧ γ t ∈ frontier U} = ∅ ∧
              IntegrableOn
                (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
                (Ici 0) ∧
              A = ∫ s in Ici (0 : ℝ),
                Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)))}
          (u x) := by
  sorry

end PDEBase.HamiltonJacobi

end
