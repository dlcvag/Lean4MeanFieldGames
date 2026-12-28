/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.CauchyValue
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.HopfLax
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Challenge: the large-time Lagrangian average formula for the effective Hamiltonian

Targets from `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`, for Theorem 4.16 of Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, lines
1023–1047), and the two lemmas its proof leaves implicit. Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Shifting a convex superlinear Hamiltonian `H(y, ·)` by `p` shifts its Legendre transform by
`-⟪p, v⟫` (used at `chapter-periodic.tex`, line 1040, in the proof of Theorem 4.16). -/
theorem lagrangianOfHamiltonian_shift {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H y)) (hsup : Superlinear (H y))
    (p v : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian (fun z q => H z (p + q)) y v =
      lagrangianOfHamiltonian H y v - inner ℝ p v := by
  sorry

/-- A continuous `ℤⁿ`-periodic Hamiltonian that is convex and superlinear in `p` at every `y` is
uniformly superlinear in `p`. -/
theorem IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ H y p := by
  sorry

/-- **Theorem 4.16, value-function form** (Tran, label `thm:H bar large time average via L`,
`chapter-periodic.tex`, statement lines 1023–1030, proof lines 1034–1047): for a continuous
`ℤⁿ`-periodic Hamiltonian `H` that is convex and superlinear in `p`, and any `p`,
`-u_p(y, t) / t → H̄(p)` as `t → ∞`, uniformly in `y`, where `u_p` is the zero-initial-data Cauchy
value function of `L(z, v) - ⟪p, v⟫`. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) (p : EuclideanSpace ℝ (Fin n)) :
    TendstoUniformly
      (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        -PDEBase.Control.cauchyValue
            (fun z v => lagrangianOfHamiltonian H z v - inner ℝ p v) (fun _ => 0) y t / t)
      (fun _ => effectiveHamiltonian hH p) Filter.atTop := by
  sorry

/-- **Theorem 4.16, supremum-over-paths form** (Tran, `chapter-periodic.tex`, lines 1023–1030):
`H̄(p) = lim_{t → ∞} sup_ω (1 / t) ∫₀ᵗ (⟪p, ω(s)⟫ - L(γ(s), ω(s))) ds`, uniformly in the endpoint
`y = γ(t)`, the supremum running over the admissible velocities `ω` of the Cauchy problem and
`γ = path y t ω`. The printed statement leaves the path class and the endpoint unstated. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_sSup_lagrangian_average {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) (p : EuclideanSpace ℝ (Fin n)) :
    TendstoUniformly
      (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        sSup {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
          PDEBase.Control.CauchyAdmissible (lagrangianOfHamiltonian H) y t ω ∧
          r = (1 / t) * ∫ s in (0 : ℝ)..t,
            (inner ℝ p (ω s) -
              lagrangianOfHamiltonian H (PDEBase.Control.path y t ω s) (ω s))})
      (fun _ => effectiveHamiltonian hH p) Filter.atTop := by
  sorry

end PDEBase.HamiltonJacobi

end
