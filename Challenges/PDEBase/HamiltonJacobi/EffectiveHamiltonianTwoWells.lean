/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: the effective Hamiltonian of a radial Hamiltonian with two wells

Open targets for Lemma 4.34 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 1816–1904), for `H(p) = φ(|p|)` and a potential `V`. The solution
module `PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells` is the optional last item of the
packet `TRAN-NONCONVEX-ONE-WELL`.

The Hamiltonians `φ₂(|p|) - V(y)` and `K(p) - V(y)`, with `K = min (φ₂ (|p|)) (φ₃ (|p|))`, tend to
`-∞` as `|p| → ∞`, so they are not coercive and `effectiveHamiltonian` does not apply to them. Their
effective Hamiltonians are cell constants (`IsCellConstant`), which are defined for any
Hamiltonian; the statements hold for every such constant.
-/

set_option autoImplicit false

open Set Filter AnalysisBase.Domains

namespace PDEBase.HamiltonJacobi

/-- **Lemma 4.34, the two formulas** (Tran, `thm:rep2`, `chapter-periodic.tex`, statement
lines 1882–1904, with the conditions `eq: H bar nonconvex radial 1` and
`eq: H bar nonconvex radial 2`, lines 1819–1840). Let `φ` be continuous on `[0, ∞)` with
`φ 0 > 0`, `φ 2 = 0`, `φ → ∞`, strictly increasing on `[0, 1]` and on `[2, ∞)` and strictly
decreasing on `[1, 2]`. Let `φ₁ = φ` on `[2, ∞)` be strictly increasing on `[0, 2]`; let `φ₂ = φ`
on `[1, 2]` be strictly decreasing on `[0, 1]` and on `[2, ∞)` with `φ₂ → -∞`; let `φ₃ = φ` on
`[0, 1]` be strictly increasing on `[1, ∞)` with `φ₃ > φ` on `(1, ∞)`; all continuous on
`[0, ∞)`. Let `V` be continuous and `ℤⁿ`-periodic with `min V = V y₀ = 0` and maximum `V y₁`.
Write `H̄`, `H̄₁`, `H̄₃` for the effective Hamiltonians of `φ(|p|) - V`, `φ₁(|p|) - V`,
`φ₃(|p|) - V`, and let `c₂` and `k` be cell constants at `p` of `φ₂(|p|) - V` and of
`K(p) - V`, with `K(p) = min (φ₂ |p|) (φ₃ |p|)`. Then
`H̄(p) = max 0 (max (H̄₁ p) k)` and
`H̄(p) = max 0 (max (H̄₁ p) (min (min c₂ (H̄₃ p)) (φ 1 - V y₁)))`.

The book writes open intervals of monotonicity; with continuity the closed ones say the same.
Coercivity of `φ(|p|) - V`, `φ₁(|p|) - V` and `φ₃(|p|) - V` is carried by `hHV`, `hH₁V`, `hH₃V`. -/
theorem effectiveHamiltonian_eq_max_min_of_radial_twoWells {n : ℕ}
    {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0)
    (hφ_lim : Tendsto φ atTop atTop) (hφ_mono₁ : StrictMonoOn φ (Icc 0 1))
    (hφ_mono₂ : StrictMonoOn φ (Ici 2)) (hφ_anti : StrictAntiOn φ (Icc 1 2))
    (hφ₁ : ContinuousOn φ₁ (Ici 0)) (hφ₁_eq : EqOn φ₁ φ (Ici 2))
    (hφ₁_mono : StrictMonoOn φ₁ (Icc 0 2))
    (hφ₂ : ContinuousOn φ₂ (Ici 0)) (hφ₂_eq : EqOn φ₂ φ (Icc 1 2))
    (hφ₂_anti₁ : StrictAntiOn φ₂ (Icc 0 1)) (hφ₂_anti₂ : StrictAntiOn φ₂ (Ici 2))
    (hφ₂_lim : Tendsto φ₂ atTop atBot)
    (hφ₃ : ContinuousOn φ₃ (Ici 0)) (hφ₃_eq : EqOn φ₃ φ (Icc 0 1))
    (hφ₃_mono : StrictMonoOn φ₃ (Ici 1)) (hφ₃_gt : ∀ r, 1 < r → φ r < φ₃ r)
    (hV : Continuous V) (hVp : IsPeriodic V) (hVnn : ∀ y, 0 ≤ V y)
    {y₀ y₁ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0) (hy₁ : ∀ y, V y ≤ V y₁)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y q => φ₁ ‖q‖ - V y))
    (hH₃V : IsPeriodicCoerciveHamiltonian (fun y q => φ₃ ‖q‖ - V y))
    (p : EuclideanSpace ℝ (Fin n)) {c₂ k : ℝ}
    (hc₂ : IsCellConstant (fun y q => φ₂ ‖q‖ - V y) p c₂)
    (hk : IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) p k) :
    effectiveHamiltonian hHV p = max 0 (max (effectiveHamiltonian hH₁V p) k) ∧
      effectiveHamiltonian hHV p = max 0 (max (effectiveHamiltonian hH₁V p)
        (min (min c₂ (effectiveHamiltonian hH₃V p)) (φ 1 - V y₁))) := by
  sorry

/-- **Lemma 4.34, evenness** (Tran, `thm:rep2`, `chapter-periodic.tex`, lines 1882–1904, "in
particular"): under the hypotheses of `effectiveHamiltonian_eq_max_min_of_radial_twoWells`, the
effective Hamiltonian `H̄` of `φ(|p|) - V(y)` is even, and so is `K̄`: if `k` is a cell constant of
`K(q) - V(y)` at `p`, it is one at `-p`. -/
theorem effectiveHamiltonian_neg_of_radial_twoWells {n : ℕ}
    {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0)
    (hφ_lim : Tendsto φ atTop atTop) (hφ_mono₁ : StrictMonoOn φ (Icc 0 1))
    (hφ_mono₂ : StrictMonoOn φ (Ici 2)) (hφ_anti : StrictAntiOn φ (Icc 1 2))
    (hφ₁ : ContinuousOn φ₁ (Ici 0)) (hφ₁_eq : EqOn φ₁ φ (Ici 2))
    (hφ₁_mono : StrictMonoOn φ₁ (Icc 0 2))
    (hφ₂ : ContinuousOn φ₂ (Ici 0)) (hφ₂_eq : EqOn φ₂ φ (Icc 1 2))
    (hφ₂_anti₁ : StrictAntiOn φ₂ (Icc 0 1)) (hφ₂_anti₂ : StrictAntiOn φ₂ (Ici 2))
    (hφ₂_lim : Tendsto φ₂ atTop atBot)
    (hφ₃ : ContinuousOn φ₃ (Ici 0)) (hφ₃_eq : EqOn φ₃ φ (Icc 0 1))
    (hφ₃_mono : StrictMonoOn φ₃ (Ici 1)) (hφ₃_gt : ∀ r, 1 < r → φ r < φ₃ r)
    (hV : Continuous V) (hVp : IsPeriodic V) (hVnn : ∀ y, 0 ≤ V y)
    {y₀ y₁ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0) (hy₁ : ∀ y, V y ≤ V y₁)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y q => φ₁ ‖q‖ - V y))
    (hH₃V : IsPeriodicCoerciveHamiltonian (fun y q => φ₃ ‖q‖ - V y)) :
    (∀ p, effectiveHamiltonian hHV (-p) = effectiveHamiltonian hHV p) ∧
      ∀ p k, IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) p k →
        IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) (-p) k := by
  sorry

end PDEBase.HamiltonJacobi
