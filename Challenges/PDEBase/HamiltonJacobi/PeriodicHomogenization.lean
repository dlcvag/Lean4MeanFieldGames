/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: periodic homogenization of the Cauchy problem

Targets from `PDEBase.HamiltonJacobi.PeriodicHomogenization`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 4.7, item 1: the limit solves the effective equation** (Tran, label
`Homogenization`, `chapter-periodic.tex`, statement lines 430–447, proof lines 561–646). Let `H`
satisfy the basic assumptions of Chapter 4. If viscosity solutions `u k` of
`∂ₜ u + H(x/εₖ, Du) = 0` in `I × ℝⁿ`, continuous there, converge locally uniformly in `I × ℝⁿ`
to `ū`, with `εₖ → 0`, then `ū` is a viscosity solution of `∂ₜ u + H̄(Du) = 0` there. Take
`I = (0, ∞)` for the book's statement. `Du` is the linear functional of the library read as a
vector through the Riesz isomorphism, and `H(x/ε, ·)` is `H ((ε k)⁻¹ • x) ·`. Continuity of the
`u k` up to `t = 0` is not used. -/
theorem isViscositySolution_homogenization_limit {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {I : Set ℝ} (hI : IsOpen I) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    {u : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))
    (hu : TendstoLocallyUniformlyOn u ū atTop (I ×ˢ Set.univ))
    (hsol : ∀ k, IsViscositySolution I
      (fun _ x ℓ => H ((ε k)⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (u k)) :
    IsViscositySolution I
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) ū := by
  sorry

/-- **Uniqueness for the effective equation** (Tran, proof of Theorem 4.7, item 2,
`chapter-periodic.tex`, lines 640–646, where the book appeals to the comparison principle of
Theorem 1.36 for `u_t + H̄(Du) = 0`, here `viscositySolution_unique`). If `p ↦ H(y, p)` is
`C`-Lipschitz for every `y`, then `H̄` is `C`-Lipschitz (Theorem 4.9), and two viscosity solutions
of `∂ₜ u + H̄(Du) = 0` in `(0, ∞) × ℝⁿ` that are bounded and Lipschitz on every strip
`[0, T] × ℝⁿ` and have the same initial value coincide on `[0, ∞) × ℝⁿ`. -/
theorem effective_solution_unique {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0}
    (hLip : ∀ y, LipschitzWith C (H y)) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₁ w₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hb₁ : ∀ T : ℝ, ∃ M L : ℝ, ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |w₁ p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |w₁ p - w₁ q| ≤ L * dist p q)
    (hb₂ : ∀ T : ℝ, ∃ M L : ℝ, ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |w₂ p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |w₂ p - w₂ q| ≤ L * dist p q)
    (hs₁ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₁)
    (hs₂ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₂)
    (hi₁ : ∀ x, w₁ (0, x) = u₀ x) (hi₂ : ∀ x, w₂ (0, x) = u₀ x) :
    ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))), w₁ p = w₂ p := by
  sorry

/-- **Theorem 4.7, item 2: convergence of the whole family** (Tran, `Homogenization`,
`chapter-periodic.tex`, statement lines 430–447, proof lines 640–646). Let `H` satisfy the basic
assumptions of Chapter 4 and let `p ↦ H(y, p)` be `C`-Lipschitz for every `y`, so that `H̄` is
Lipschitz (Theorem 4.9) and the effective equation has a comparison principle. Let `uE ε`, for
`ε > 0`, be viscosity solutions of `∂ₜ u + H(x/ε, Du) = 0` in `(0, ∞) × ℝⁿ` with the initial value
`u₀` (a bounded Lipschitz function), and suppose the family is bounded and equi-Lipschitz on every
strip `[0, T] × ℝⁿ`. Then there is a viscosity solution `ū` of `∂ₜ u + H̄(Du) = 0` in
`(0, ∞) × ℝⁿ` with `ū(0, ·) = u₀`, bounded and Lipschitz on every strip, and `uE ε → ū` locally
uniformly on `[0, ∞) × ℝⁿ` as `ε → 0⁺` (uniformly on every compact subset), not only along a
subsequence. By `effective_solution_unique` it is the only such solution.

The equi-Lipschitz hypothesis replaces the book's appeal to Theorem 1.36 for the estimates on
`u^ε`; the existence of `u^ε` is not asked. -/
theorem homogenization_cauchy {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (_hu₀b : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (_hu₀L : ∃ L : ℝ, ∀ x y, |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hbd : ∀ T : ℝ, ∃ M L : ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |uE ε p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |uE ε p - uE ε q| ≤ L * dist p q) :
    ∃ ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) ū ∧
      (∀ x, ū (0, x) = u₀ x) ∧
      (∀ T : ℝ, ∃ M L : ℝ, ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |ū p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
          |ū p - ū q| ≤ L * dist p q) ∧
      ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
        K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) →
        TendstoUniformlyOn (fun ε => uE ε) ū (𝓝[>] 0) K := by
  sorry

end PDEBase.HamiltonJacobi

end
