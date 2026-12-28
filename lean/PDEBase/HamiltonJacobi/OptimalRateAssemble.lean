/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateUpper
import PDEBase.HamiltonJacobi.OptimalRateOsc
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex
import PDEBase.HamiltonJacobi.OptimalRateHopfLaxTouch

/-!
# The upper bound of Corollary 6.21 with explicit constants

Tran, `chapter-convextorus.tex`, Lemma 6.20 and Corollary 6.21. The pointwise estimate
`upper_pointwise` is applied at the points where `u (t, ·)` is differentiable, which are dense, and
extended to all points by continuity. The constant is `upperConst n K C M Λ`, which does not
depend on the initial datum.

## Main declarations

* `PDEBase.HamiltonJacobi.upper_bound_quantitative`: the upper bound with explicit constant.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **The upper bound `uE ε ≤ u + C' ε` with an explicit constant** (Tran, Lemma 6.20 and
Corollary 6.21). The constant `upperConst n K C M Λ` depends only on the dimension, the Lipschitz
constant `K` of the datum, the constant `C` of the rate of the backward characteristics, the
oscillation bound `M` of the cell solutions and the uniform Lipschitz bound `Λ` of `uE ε`. -/
theorem upper_bound_quantitative {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (hHbar : ContDiff ℝ 1 (effectiveHamiltonian hH))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    (C M Λ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hΛ0 : 0 ≤ Λ)
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hstrip : ∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε))
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u)
    (hΛ : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x y,
      |uE ε (t, x) - uE ε (t, y)| ≤ Λ * ‖x - y‖)
    (hosc : ∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ K → ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
        ∀ y z, |v y - v z| ≤ M)
    (hchar : ∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ K →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
        (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
        Continuous v ∧ IsPeriodic v ∧ IsCellSolution H p (effectiveHamiltonian hH p) v ∧
        IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ ∧
        ∀ s : ℝ, s < 0 → ‖s⁻¹ • (ξ s - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ C / (-s)) :
    ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x,
      uE ε (t, x) ≤ u (t, x) + upperConst n K C M Λ * ε := by
  intro ε hε t ht x
  have hcst : 0 ≤ upperConst n K C M Λ * ε :=
    mul_nonneg (upperConst_nonneg K.coe_nonneg hC hM hΛ0) hε.le
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    rw [hinit ε hε, hu_init]
    linarith
  have hconv := hH.convexOn_effectiveHamiltonian (hT.convexOn hH)
  have hcont := hH.continuous_effectiveHamiltonian
  have hsup := effectiveHamiltonian_superlinear_bound hH hT
  have hlip := lipschitzWith_of_strips hconv hcont hsup hu₀b hu₀L hu hu_init hu_strip htpos
  -- the inequality at differentiability points
  have hpt : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      uE ε (t, y) ≤ u (t, y) + upperConst n K C M Λ * ε := by
    filter_upwards [hlip.ae_differentiableAt] with y hy
    obtain ⟨hp, heq⟩ := hopfLax_touching hconv hcont hHbar hsup hu₀b hu₀L hu hu_init hu_strip
      htpos hy
    obtain ⟨v, x₀, ξ, hv1, hv2, hv3, hv4, hv5⟩ := hchar _ hp
    have := upper_pointwise hH hT hε (hsol ε hε).1 (hstrip ε hε) hu₀L (hinit ε hε) hΛ0
      (hΛ ε hε) hp (hosc _ hp v hv1 hv2 hv3) hv4 hv5 t htpos y
    linarith
  have hdense := Measure.dense_of_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (p := fun y => uE ε (t, y) ≤ u (t, y) + upperConst n K C M Λ * ε) hpt
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin n) |
      uE ε (t, y) ≤ u (t, y) + upperConst n K C M Λ * ε} := by
    have h1 : Continuous fun y : EuclideanSpace ℝ (Fin n) => uE ε (t, y) := by
      have : LipschitzWith (Real.toNNReal Λ) (fun y : EuclideanSpace ℝ (Fin n) => uE ε (t, y)) :=
        LipschitzWith.of_dist_le_mul fun a b => by
          rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hΛ0]
          exact hΛ ε hε t ht a b
      exact this.continuous
    have h2 : Continuous fun y : EuclideanSpace ℝ (Fin n) => u (t, y) :=
      hlip.continuous
    exact isClosed_le h1 (h2.add continuous_const)
  have hall : closure {y : EuclideanSpace ℝ (Fin n) |
      uE ε (t, y) ≤ u (t, y) + upperConst n K C M Λ * ε} = univ := hdense.closure_eq
  rw [hcl.closure_eq] at hall
  have hx : x ∈ {y : EuclideanSpace ℝ (Fin n) |
      uE ε (t, y) ≤ u (t, y) + upperConst n K C M Λ * ε} := by rw [hall]; trivial
  exact hx

end PDEBase.HamiltonJacobi
