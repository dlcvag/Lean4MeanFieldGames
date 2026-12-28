/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LaxOleinikSemigroup
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: the Lax–Oleinik semigroup solves the Cauchy problem

Target from `PDEBase.Control.LaxOleinikViscosity`, for the optimal control formula (Theorem 2.25,
`chapter2-HJ.tex`, lines 816–820) read for the Lax–Oleinik semigroup of Definition 7.3
(`chapter-weakkam.tex`, lines 148–168). The statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set

noncomputable section

namespace PDEBase.Control

/-- **The Lax–Oleinik semigroup solves the Cauchy problem** (Tran, `chapter-weakkam.tex`,
lines 148–168, via Theorem 2.25, `chapter2-HJ.tex`, lines 816–820). Under `IsPeriodicTonelli L θ`,
for continuous `ℤⁿ`-periodic `u₀`, `(t, x) ↦ laxOleinikSemigroup L t u₀ x` is a viscosity
solution of `∂_t u + hamOfTonelli L x (Du) = 0` on `(0, ∞) × ℝⁿ`, equals `u₀` at `t = 0`, and
is continuous and bounded on every strip `[0, T] × ℝⁿ`. -/
theorem laxOleinikSemigroup_isViscositySolution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi (0 : ℝ))
        (fun _ x D => hamOfTonelli L x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
        (fun p => laxOleinikSemigroup L p.1 u₀ p.2) ∧
      (∀ x, laxOleinikSemigroup L 0 u₀ x = u₀ x) ∧
      (∀ T : ℝ, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        laxOleinikSemigroup L p.1 u₀ p.2) (Set.Icc 0 T ×ˢ Set.univ)) ∧
      (∀ T : ℝ, Bornology.IsBounded ((fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        laxOleinikSemigroup L p.1 u₀ p.2) '' (Set.Icc 0 T ×ˢ Set.univ))) := by
  sorry

end PDEBase.Control

end
