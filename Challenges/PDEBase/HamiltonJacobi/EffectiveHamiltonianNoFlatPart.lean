/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: no flat part along an unbounded zero curve of the potential

Target from `PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart`, for Theorem 4.26 of Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, lines
1370–1406) and Definition 4.22 (lines 1238–1242). The statement is the proved one, with `sorry`
for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 4.26** (Tran, label `thm: H bar has no flat part`, `chapter-periodic.tex`,
statement lines 1370–1382): for `H(y, p) = ½‖p‖² − V(y)` with `V ≥ 0` continuous and periodic, if
`{V = 0}` contains a unit-speed `C¹` curve `ξ : [0, ∞) → ℝⁿ` with `ξ(τ_m) / τ_m → p₀ ≠ 0`
along `τ_m → ∞`, then `H̄(λ p₀) > 0` for every `λ > 0` and the zero set of `H̄`, its minimum
level, has empty interior. -/
theorem effectiveHamiltonian_half_sq_sub_no_flat_part {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y)
    {ξ ξ' : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ξ (ξ' s) (Set.Ici 0) s)
    (hξ'_cont : ContinuousOn ξ' (Set.Ici 0))
    (hξ'_norm : ∀ s ∈ Set.Ici (0 : ℝ), ‖ξ' s‖ = 1)
    (hξ_zero : ∀ s ∈ Set.Ici (0 : ℝ), V (ξ s) = 0)
    {τ : ℕ → ℝ} (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0)
    (hlim : Filter.Tendsto (fun m => (τ m)⁻¹ • ξ (τ m)) Filter.atTop (nhds p₀)) :
    (∀ lam : ℝ, 0 < lam → 0 < effectiveHamiltonian hH (lam • p₀)) ∧
      interior {p | effectiveHamiltonian hH p = 0} = ∅ := by
  sorry

end PDEBase.HamiltonJacobi

end
