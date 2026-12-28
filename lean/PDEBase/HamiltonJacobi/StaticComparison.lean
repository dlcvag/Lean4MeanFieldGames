/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticComparisonModulus

/-!
# Comparison Principle and Uniqueness for the Static Hamilton–Jacobi Equation

This file formalizes Theorem 1.18 (`Comparison principle for static equation`, `chapter1-HJ.tex`,
lines 827–831; proof lines 840–941) and Corollary 1.20 (lines 957–960; proof lines 962–964) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

For the static equation `u + H(x, Du) = 0` in `ℝⁿ` under the Lipschitz structure condition
`\eqref{con:H-Lip}` (`|H(x, p) - H(y, p)| ≤ C(1 + ‖p‖)‖x - y‖` and
`|H(x, p) - H(x, q)| ≤ C‖p - q‖`), any bounded uniformly continuous static viscosity subsolution
lies below any bounded uniformly continuous static viscosity supersolution, and consequently
bounded uniformly continuous static viscosity solutions are unique.

Tran's five-step doubling-of-variables argument is carried out once, in the generality of
Remark 1.21, in `PDEBase.HamiltonJacobi.staticViscosity_comparison_of_modulus`. Theorem 1.18 is
its case with the linear modulus `ω r = C * r`.

## Main declarations

* `PDEBase.HamiltonJacobi.staticViscosity_comparison`: Theorem 1.18 (comparison principle).
* `PDEBase.HamiltonJacobi.staticViscosity_unique`: Corollary 1.20 (uniqueness).
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Theorem 1.18: Comparison principle for the static equation -/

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
  -- Remark 1.21 with the linear modulus `ω r = C * r`. That version needs no sign on `C`; the
  -- hypothesis `0 ≤ C` stays because Tran states the theorem with it.
  have _ := hC
  have hω : Tendsto (fun r : ℝ => C * r) (𝓝[≥] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => C * r) (𝓝 0) (𝓝 (C * 0)) :=
      tendsto_id.const_mul C
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact staticViscosity_comparison_of_modulus hω
    (fun x y p => by simpa only [mul_assoc] using hHx x y p) hHp
    hu_bdd hu_uc hv_bdd hv_uc hu_sub hv_sup

/-! ### Corollary 1.20: Uniqueness of bounded uniformly continuous static viscosity solutions -/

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
  ext x
  exact le_antisymm
    (staticViscosity_comparison hC hHx hHp hu_bdd hu_uc hv_bdd hv_uc hu_sol.1 hv_sol.2 x)
    (staticViscosity_comparison hC hHx hHp hv_bdd hv_uc hu_bdd hu_uc hv_sol.1 hu_sol.2 x)

end PDEBase.HamiltonJacobi
