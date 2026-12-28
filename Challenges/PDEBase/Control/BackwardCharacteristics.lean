/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.Path
import PDEBase.Spec.Control.CauchyValue
import PDEBase.Spec.Control.LaxOleinikSemigroup
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: Lax–Oleinik minimizers and backward characteristics

Targets from `PDEBase.Control.BackwardCharacteristics`, for the existence of a minimizer of the
Lax–Oleinik semigroup (`chapter-weakkam.tex`, lines 171–174) and Theorem 6.11 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-convextorus.tex`, lines 645–697).
Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

/-- **Existence and `C¹` regularity of a Lax–Oleinik minimizer** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 171–174): under
`IsPeriodicTonelli L θ`, for Lipschitz `ℤⁿ`-periodic `u₀`, `t > 0`, and `x ∈ ℝⁿ`, the infimum
defining `laxOleinikSemigroup L t u₀ x` over `CauchyAdmissible L x t` (the `L¹` / AC class of
finding `TRAN-DEF-2-22-AC`) is attained by a velocity `ω` whose path `path x t ω` is `C¹` on
`[0, t]` with `ω = derivWithin (path x t ω) (Set.Icc 0 t)` a.e. on `(0, t]`. -/
theorem exists_laxOleinikSemigroup_minimizer {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {K₀ : NNReal}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x t ω ∧
      laxOleinikSemigroup L t u₀ x = cauchyAction L u₀ x t ω ∧
      ContDiffOn ℝ 1 (path x t ω) (Set.Icc 0 t) ∧
      ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Ioc 0 t),
        ω r = derivWithin (path x t ω) (Set.Icc 0 t) r := by
  sorry

/-- **Theorem 6.11 (Backward characteristics)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 645–697, label `thm: backward characteristics E-p`):
under `IsPeriodicTonelli L θ`, for every `p ∈ ℝⁿ`, continuous `ℤⁿ`-periodic cell solution `v` of
`hamOfTonelli L y (p + Dv) = c` (where `c = effectiveHamiltonian _ p` by `isCellConstant_unique`),
and `x ∈ ℝⁿ`, there exists a `C¹` curve `ξ : (-∞, 0] → ℝⁿ` with `ξ 0 = x` satisfying
`⟨p, ξ(t₁)⟩ + v(ξ(t₁)) - ⟨p, ξ(t₂)⟩ - v(ξ(t₂)) = ∫ t in t₂..t₁, (L(ξ(t), ξ'(t)) + c)` for all
`t₂ < t₁ ≤ 0`. -/
theorem exists_backward_characteristic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (p : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hv : PDEBase.HamiltonJacobi.IsCellSolution (hamOfTonelli L) p c v)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), ξ 0 = x ∧ ContDiffOn ℝ 1 ξ (Set.Iic 0) ∧
      ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
        inner ℝ p (ξ t₁) + v (ξ t₁) - inner ℝ p (ξ t₂) - v (ξ t₂) =
          ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) := by
  sorry

end PDEBase.Control

end
