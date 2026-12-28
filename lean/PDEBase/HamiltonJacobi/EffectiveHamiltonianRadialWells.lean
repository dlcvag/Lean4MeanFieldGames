/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.RadialWells
import PDEBase.HamiltonJacobi.RadialWellsInduction
import PDEBase.HamiltonJacobi.RadialWellsLargeOscillation

/-!
# Effective Hamiltonian of a radial Hamiltonian with several wells

Solution module for `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianRadialWells`, proving
Theorem 4.35 (`effectiveHamiltonian_eq_of_radialWells`, `effectiveHamiltonian_neg_of_radialWells`)
and Remark 4.36 (ii) (`effectiveHamiltonian_eq_max_of_radialWells_large_oscillation`) from Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`,
lines 2044–2152).
-/

set_option autoImplicit false

open Set Filter AnalysisBase.Domains

namespace PDEBase.HamiltonJacobi

/-- **Theorem 4.35, the recursive formulas** (Tran, `Maintheorem`, `chapter-periodic.tex`,
statement lines 2090–2101, setting lines 2044–2088). Let `φ` be a radial profile with `m` wells
and `φs` its monotone branches (`IsRadialWellProfile`, `IsRadialWellBranches`), and let `V` be
continuous and `ℤⁿ`-periodic with a minimum point `y₀` and a maximum point `y₁`. Write `H̄ₘ`,
`Φ̄₂ₘ` and `H̄ₘ₋₁` for the effective Hamiltonians of `φ(|p|) - V`, `φs (2m) (|p|) - V` and
`max (φ |p|) (φs (2m-2) |p|) - V`, and let `k` and `c` be cell constants at `p` of
`k_{m-1}(|p|) - V`, with `k_{m-1} = min φ (φs (2m-1))`, and of `φs (2m-1) (|p|) - V`. Then
`H̄ₘ(p) = max (max k (Φ̄₂ₘ p)) (φ (s (2m)) - min V)` and
`k = min (min (H̄ₘ₋₁ p) c) (φ (s (2m-1)) - max V)`.

Coercivity of the three coercive separable Hamiltonians is carried by `hHV`, `hΦV`, `hHm1V`. -/
theorem effectiveHamiltonian_eq_of_radialWells {n m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    {φs : ℕ → ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hΦV : IsPeriodicCoerciveHamiltonian (fun y q => φs (2 * m) ‖q‖ - V y))
    (hHm1V : IsPeriodicCoerciveHamiltonian
      (fun y q => max (φ ‖q‖) (φs (2 * m - 2) ‖q‖) - V y))
    (p : EuclideanSpace ℝ (Fin n)) {k c : ℝ}
    (hk : IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k)
    (hc : IsCellConstant (fun y q => φs (2 * m - 1) ‖q‖ - V y) p c) :
    effectiveHamiltonian hHV p =
        max (max k (effectiveHamiltonian hΦV p)) (φ (s (2 * m)) - V y₀) ∧
      k = min (min (effectiveHamiltonian hHm1V p) c) (φ (s (2 * m - 1)) - V y₁) :=
  ⟨radialWells_H_formula hφ hφs hV hVp hy₀ hy₁ hHV hΦV p hk,
    radialWells_k_formula hφ hφs hV hVp hy₀ hy₁ hHm1V p hk hc⟩

/-- **Theorem 4.35, evenness** (Tran, `Maintheorem`, `chapter-periodic.tex`, lines 2090–2101,
"in particular"): under the hypotheses of `effectiveHamiltonian_eq_of_radialWells`, `H̄ₘ` is even,
and so is `K̄ₘ₋₁`: a cell constant of `k_{m-1}(|q|) - V(y)` at `p` is one at `-p`. -/
theorem effectiveHamiltonian_neg_of_radialWells {n m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
    {φs : ℕ → ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    (hV : Continuous V) (hVp : IsPeriodic V)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y)) :
    (∀ p, effectiveHamiltonian hHV (-p) = effectiveHamiltonian hHV p) ∧
      ∀ p k, IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k →
        IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) (-p) k := by
  have hm1 : 1 ≤ m := hφ.one_le
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨d, rfl⟩
  exact radialWells_even_aux d hφ hφs hV hVp hHV

/-- **Remark 4.36 (ii)** (Tran, `rem:flat`, `chapter-periodic.tex`, lines 2130–2152): under the
hypotheses of Theorem 4.35, if `osc V = max V - min V ≥ φ (s (2m-1)) - φ (s (2m))`, then
`H̄ₘ = max Φ̄₂ₘ (φ (s (2m)) - min V)` and `H̄ₘ` is level-set quasiconvex. The book derives it from
Corollary 4.33 without proof. Item (i) of the remark, the same formulas under relaxed monotonicity
"by approximation", is not stated: its relaxed hypotheses leave the branches `φs` unspecified. -/
theorem effectiveHamiltonian_eq_max_of_radialWells_large_oscillation {n m : ℕ} {s : ℕ → ℝ}
    {φ : ℝ → ℝ} {φs : ℕ → ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsRadialWellProfile m s φ) (hφs : IsRadialWellBranches m s φ φs)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hosc : φ (s (2 * m - 1)) - φ (s (2 * m)) ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hΦV : IsPeriodicCoerciveHamiltonian (fun y q => φs (2 * m) ‖q‖ - V y)) :
    (∀ p, effectiveHamiltonian hHV p =
        max (effectiveHamiltonian hΦV p) (φ (s (2 * m)) - V y₀)) ∧
      QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hHV) :=
  effectiveHamiltonian_eq_max_of_radialWells_large_oscillation_aux hφ hφs hV hVp hy₀ hy₁ hosc hHV
    hΦV

end PDEBase.HamiltonJacobi
