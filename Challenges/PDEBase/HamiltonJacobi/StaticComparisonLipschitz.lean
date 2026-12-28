/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: comparison for the static equation when one function is Lipschitz

Targets from `PDEBase.HamiltonJacobi.StaticComparisonLipschitz`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Remark 1.21, item 3 (`v` Lipschitz)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

If `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, `u` is a bounded continuous
static viscosity subsolution of `u + H(x, Du) = 0` on `ℝⁿ`, and `v` is a bounded `L`-Lipschitz
static viscosity supersolution of `u + H(x, Du) = 0` on `ℝⁿ`, then `u x ≤ v x` for all `x`. -/
theorem staticViscosity_comparison_of_lipschitz_right {n : ℕ} {L : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_cont : Continuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_lip : LipschitzWith L v)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
    (hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v) :
    ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ v x := by
  sorry

/-- **Remark 1.21, item 3 (`u` Lipschitz)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

If `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, `u` is a bounded `L`-Lipschitz
static viscosity subsolution of `u + H(x, Du) = 0` on `ℝⁿ`, and `v` is a bounded continuous
static viscosity supersolution of `u + H(x, Du) = 0` on `ℝⁿ`, then `u x ≤ v x` for all `x`.
Proved from `staticViscosity_comparison_of_lipschitz_right` by negation symmetry. -/
theorem staticViscosity_comparison_of_lipschitz_left {n : ℕ} {L : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_lip : LipschitzWith L u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_cont : Continuous v)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
    (hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v) :
    ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ v x := by
  sorry

/-- **Uniqueness with one Lipschitz solution** (Corollary of Remark 1.21, item 3,
`rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

If `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, and `u, v` are bounded
continuous static viscosity solutions of `u + H(x, Du) = 0` on `ℝⁿ` with `u` globally Lipschitz,
then `u = v`. -/
theorem staticViscosity_unique_of_lipschitz {n : ℕ} {L : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_lip : LipschitzWith L u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_cont : Continuous v)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
    (hv_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v) :
    u = v := by
  sorry

end PDEBase.HamiltonJacobi

end
