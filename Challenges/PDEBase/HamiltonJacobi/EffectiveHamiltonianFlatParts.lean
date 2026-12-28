/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.FlatParts

/-!
# Challenge: flat parts of the effective Hamiltonian

Targets for Section 4.4.2 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 1238–1366): Theorem 4.23 and Example 4.25, for the mechanical
Hamiltonian `H(y, p) = ½ |p|² - V(y)`. They are proved in
`PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`.
-/

set_option autoImplicit false

namespace PDEBase.HamiltonJacobi

/-- Under Definition 4.22, when `f` attains its minimum at `p₀`, `f` has a flat part at its
minimum exactly when the level set `{f = f p₀}` has nonempty interior (Tran,
`chapter-periodic.tex`, lines 1238–1242). -/
theorem hasFlatPartAtMin_iff_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn f Set.univ p₀) :
    HasFlatPartAtMin f ↔ (interior {p | f p = f p₀}).Nonempty := by
  sorry

/-- **Theorem 4.23, quantitative form** (Tran, `thm: flat part H bar`, `chapter-periodic.tex`,
statement lines 1253–1258, proof lines 1266–1304): for `H(y, p) = ½ |p|² - V(y)` with `V`
continuous, `ℤⁿ`-periodic, `V ≥ 0`, `V(y₀) = 0`, and every zero of `V` in `[0, 1]ⁿ` lying in
`(0, 1)ⁿ`, there is `r > 0` with `H̄(p) = 0` for `|p| < r`. -/
theorem effectiveHamiltonian_half_sq_sub_eq_zero_near_zero {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (htrap : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → V y = 0 →
      ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r > 0, ∀ p, ‖p‖ < r → effectiveHamiltonian hH p = 0 := by
  sorry

/-- **Theorem 4.23** (Tran, `thm: flat part H bar`, `chapter-periodic.tex`, statement lines
1253–1258): under the same hypotheses, `H̄` has a flat part at its minimum. -/
theorem hasFlatPartAtMin_effectiveHamiltonian_half_sq_sub {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (htrap : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → V y = 0 →
      ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    HasFlatPartAtMin (effectiveHamiltonian hH) := by
  sorry

/-- **Example 4.25, dimension-splitting formula** (Tran, `chapter-periodic.tex`, lines
1348–1366): for `V(y₁, y₂) = V₀(y₁)`, `H̄(p₁, p₂) = K̄(p₁) + ½ p₂²`, where `K̄` is the effective
Hamiltonian of `K(y₁, p₁) = ½ |p₁|² - V₀(y₁)` in dimension one. -/
theorem effectiveHamiltonian_half_sq_sub_fst
    {V₀ : ℝ → ℝ}
    (hK : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 1) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 2) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    effectiveHamiltonian hH p =
      effectiveHamiltonian hK (EuclideanSpace.single (0 : Fin 1) (p 0)) + 1 / 2 * p 1 ^ 2 := by
  sorry

/-- **Example 4.25, absence of a flat part** (Tran, `chapter-periodic.tex`, lines 1348–1366):
for `V(y₁, y₂) = V₀(y₁)` with `V₀` continuous, `V₀ ≥ 0` and `V₀(t₀) = 0`, `H̄` has no flat part at
its minimum. -/
theorem not_hasFlatPartAtMin_half_sq_sub_fst
    {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀)
    (hK : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 1) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 2) => 1 / 2 * ‖p‖ ^ 2 - V₀ (y 0)))
    (hV₀nn : ∀ t, 0 ≤ V₀ t) {t₀ : ℝ} (ht₀ : V₀ t₀ = 0) :
    ¬ HasFlatPartAtMin (effectiveHamiltonian hH) := by
  sorry

/-- In Example 4.25 (`chapter-periodic.tex`, lines 1353–1357), when `V₀ (1 / 2) = 0`, the trapping
hypothesis of Theorem 4.23 fails at `(1/2, 0)`. -/
theorem not_trap_half_sq_sub_fst {V₀ : ℝ → ℝ} (h : V₀ (1 / 2) = 0) :
    ¬ ∀ y : EuclideanSpace ℝ (Fin 2), (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → V₀ (y 0) = 0 →
      ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := by
  sorry

end PDEBase.HamiltonJacobi
