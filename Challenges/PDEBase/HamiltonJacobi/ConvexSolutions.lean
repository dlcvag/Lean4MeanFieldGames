/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: solutions of convex static equations

Targets from `PDEBase.HamiltonJacobi.ConvexSolutions`, for Theorem 2.34 and Corollary 2.36 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`,
lines 1220–1231 and 1332–1339). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 2.34** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`Lec18 - thm2`, `chapter2-HJ.tex`, lines 1220–1231; proof at lines 1236–1272):

Let `λ ∈ ℝ` and let `H : ℝⁿ → ℝⁿ → ℝ` be bounded and uniformly continuous on `ℝⁿ × B(0, R)`
for every `R > 0`, and convex in `p`. A `K`-Lipschitz function `u : ℝⁿ → ℝ` is a static
viscosity solution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if `λ u(x) + H(x, p) = 0` for
every `x ∈ ℝⁿ` and every `p ∈ D⁻u(x)`. -/
theorem isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex {n : ℕ} {K : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ p ∈ AnalysisBase.Convex.frechetSubdiff u x,
        lam * u x + H x p = 0 := by
  sorry

/-- **Corollary 2.36(i)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`cor: inf stability`, `chapter2-HJ.tex`, lines 1332–1336):

For `λ ∈ ℝ` and `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` (`R > 0`) and convex in
`p`, the pointwise minimum of two Lipschitz static viscosity solutions of `λ u + H(x, Du) = 0`
on `ℝⁿ` is a static viscosity solution. -/
theorem isStaticViscositySolution_min_of_convex {n : ℕ} {K₁ K₂ : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hu₁ : LipschitzWith K₁ u₁) (hu₂ : LipschitzWith K₂ u₂)
    (hsol₁ : IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u₁)
    (hsol₂ : IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u₂) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p)
      (fun x => min (u₁ x) (u₂ x)) := by
  sorry

/-- **Corollary 2.36(ii)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`cor: inf stability`, `chapter2-HJ.tex`, lines 1332–1338):

Under `λ ≥ 0`, `IsCoerciveStaticHamiltonian H`, and convexity of `H` in `p`, if `{f i}_{i ∈ ι}`
(`ι` nonempty) is a family of Lipschitz static viscosity solutions of `λ u + H(x, Du) = 0` on
`ℝⁿ` whose pointwise infimum `u(x) = ⨅ i, f i x` is finite (pointwise bounded below), then `u`
is a static viscosity solution of `λ u + H(x, Du) = 0` on `ℝⁿ`. -/
theorem isStaticViscositySolution_iInf_of_convex {n : ℕ} {ι : Type*} [Nonempty ι]
    {lam : ℝ} (hlam : 0 ≤ lam)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : ∀ i, ∃ K : NNReal, LipschitzWith K (f i))
    (hf_sol : ∀ i, IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) (f i))
    (hbdd : ∀ x, BddBelow (Set.range fun i => f i x)) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) (fun x => ⨅ i, f i x) := by
  sorry

end PDEBase.HamiltonJacobi

end
