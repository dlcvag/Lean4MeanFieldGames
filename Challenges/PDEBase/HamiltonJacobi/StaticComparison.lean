/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: comparison and uniqueness for the static equation

Targets from `PDEBase.HamiltonJacobi.StaticComparison`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.18 (Comparison principle for the static equation)** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `Comparison principle for static equation`,
`chapter1-HJ.tex`, lines 827–831; proof lines 840–941):

Under the Lipschitz structure condition `\eqref{con:H-Lip}` on `H`, if `u, v ∈ BUC(ℝⁿ)` are a
static viscosity subsolution and a static viscosity supersolution of `u + H(x, Du) = 0` on `ℝⁿ`,
respectively, then `u x ≤ v x` for all `x ∈ ℝⁿ`. -/
theorem staticViscosity_comparison {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hHx : ∀ x y p, |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖)
    (hHp : ∀ x p q, |H x p - H x q| ≤ C * ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_uc : UniformContinuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_uc : UniformContinuous v)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
    (hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v) :
    ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ v x := by
  sorry

/-- **Corollary 1.20 (Uniqueness of viscosity solutions of the static equation)** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter1-HJ.tex`, lines 957–960;
proof lines 962–964):

Under the Lipschitz structure condition `\eqref{con:H-Lip}` on `H`, if `u, v ∈ BUC(ℝⁿ)` are both
static viscosity solutions of `u + H(x, Du) = 0` on `ℝⁿ`, then `u = v`. -/
theorem staticViscosity_unique {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hHx : ∀ x y p, |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖)
    (hHp : ∀ x p q, |H x p - H x q| ≤ C * ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_uc : UniformContinuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_uc : UniformContinuous v)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
    (hv_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v) :
    u = v := by
  sorry

end PDEBase.HamiltonJacobi

end
