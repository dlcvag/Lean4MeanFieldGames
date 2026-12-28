/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: almost-everywhere subsolutions of convex static equations

Targets from `PDEBase.HamiltonJacobi.ConvexSubsolutions`, for Theorem 2.32 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 1158–1166). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 2.32** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`Lec18 - thm1`, `chapter2-HJ.tex`, lines 1158–1166; proof at lines 1168–1205):
For `λ ∈ ℝ` and a Hamiltonian `H : ℝⁿ → ℝⁿ → ℝ` that is bounded and uniformly continuous on
`ℝⁿ × B(0, R)` for every `R > 0` and convex in `p`, a `K`-Lipschitz function `u : ℝⁿ → ℝ` is a
static viscosity subsolution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if
`λ u(x) + H(x, ∇u(x)) ≤ 0` for Lebesgue-almost every `x ∈ ℝⁿ`. -/
theorem isStaticViscositySubsolution_iff_ae_of_convex {n : ℕ} {K : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ᵐ x ∂MeasureTheory.volume, lam * u x + H x (gradient u x) ≤ 0 := by
  sorry

end PDEBase.HamiltonJacobi

end
