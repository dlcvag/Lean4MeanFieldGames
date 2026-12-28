/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: Theorem 1.46, the rate `√ε` by the nonlinear adjoint method

Open target for Theorem 1.46 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter1-HJ.tex`, lines 2372–2380). The solution module
`PDEBase.HamiltonJacobi.StaticViscousRateAdjointMethod` does not exist yet.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.46** (Tran, `Rate of convergence for static problem new`, `chapter1-HJ.tex`,
statement lines 2372–2380): rate of convergence `√ε` of the vanishing viscosity approximation of
the static problem, by the nonlinear adjoint method.

Let `H` satisfy `Lec11-coercivity of H` (lines 2257–2265): `H` is `C^∞` on `ℝⁿ × ℝⁿ`, bounded and
uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, `|D_xH(x, p)| ≤ Cₓ (1 + |p|)`, and
`H(x, p) / |p| → ∞` as `|p| → ∞` uniformly in `x`. Then there is `C ≥ 0` such that for every
`ε ∈ (0, 1)`, every smooth bounded solution `w` with bounded gradient of
`w + H(x, Dw) = ε Δw` in `ℝⁿ` (the book's `uᵋ`) and every Lipschitz viscosity solution `u` of
`u + H(x, Du) = 0` in `ℝⁿ`, `|w - u| ≤ C √ε` on `ℝⁿ`.

The book fixes `uᵋ` and `u` as the unique solutions, which it takes to exist from Bernstein's method
and Corollary 1.28. Here they are quantified, with `C` chosen before them, which is the book's
reading since both are unique. The superlinearity is written as `M |p| ≤ H(x, p)` for
`|p| ≥ R(M)`. `D_xH(x, p)` is `fderiv` in `x`, the true derivative since `H` is smooth, and `Dw` is
`gradient w`, also the true gradient. The viscosity solution is that of Definition 1.9. -/
theorem static_vanishing_viscosity_rate_adjoint {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {Cx : ℝ}
    (hH_smooth : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H z.1 z.2))
    (hH_bdd : ∀ R > 0,
      Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R)))
    (hH_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
    (hH_x : ∀ x p : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fun y => H y p) x‖ ≤ Cx * (1 + ‖p‖))
    (hH_super : ∀ M : ℝ, ∃ R : ℝ, ∀ x p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M * ‖p‖ ≤ H x p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ w u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ w → Bornology.IsBounded (Set.range w) →
        (∃ G : ℝ, ∀ x, ‖gradient w x‖ ≤ G) →
        (∀ x, w x + H x (gradient w x) = ε * Laplacian.laplacian w x) →
        (∃ K : ℝ≥0, LipschitzWith K u) →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u →
        ∀ x, |w x - u x| ≤ C * Real.sqrt ε := by
  sorry

end PDEBase.HamiltonJacobi

end
