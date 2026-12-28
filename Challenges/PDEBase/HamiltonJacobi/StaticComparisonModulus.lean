/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: comparison for the static equation under a modulus condition

Targets from `PDEBase.HamiltonJacobi.StaticComparisonModulus` for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (Remark 1.21, modulus version of Theorem 1.18
and of Corollary 1.20). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Remark 1.21 (modulus version of Theorem 1.18)** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `rem:2-comment`, `chapter1-HJ.tex`, lines 966–978, condition
`\eqref{con:H-modulus}` at lines 970–973; the proof is that of Theorem 1.18, lines 840–941):

Suppose `ω : ℝ → ℝ` satisfies `ω(r) → 0` as `r → 0+` and `H` satisfies
`|H x p - H y p| ≤ ω ((1 + ‖p‖) ‖x - y‖)` and `|H x p - H x q| ≤ ω ‖p - q‖` for all `x y p q`.
If `u, v ∈ BUC(ℝⁿ)` are a static viscosity subsolution and a static viscosity supersolution of
`u + H(x, Du) = 0` on `ℝⁿ`, then `u ≤ v`. -/
theorem staticViscosity_comparison_of_modulus {n : ℕ} {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hHx : ∀ x y p, |H x p - H y p| ≤ ω ((1 + ‖p‖) * ‖x - y‖))
    (hHp : ∀ x p q, |H x p - H x q| ≤ ω ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_uc : UniformContinuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_uc : UniformContinuous v)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
    (hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v) :
    ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ v x := by
  sorry

/-- **Remark 1.21 (uniqueness under the modulus condition)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter1-HJ.tex`, lines 966–978, with Corollary 1.20, lines 957–964):
under the modulus condition of `staticViscosity_comparison_of_modulus`, two `BUC(ℝⁿ)` static
viscosity solutions of `u + H(x, Du) = 0` on `ℝⁿ` coincide. -/
theorem staticViscosity_unique_of_modulus {n : ℕ} {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hHx : ∀ x y p, |H x p - H y p| ≤ ω ((1 + ‖p‖) * ‖x - y‖))
    (hHp : ∀ x p q, |H x p - H x q| ≤ ω ‖p - q‖)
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
