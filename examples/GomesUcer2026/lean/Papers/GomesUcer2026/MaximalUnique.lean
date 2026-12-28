/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongTransport

/-!
# The last step of the uniqueness of the density

Gomes and Üçer, proof of Theorem `maximal-u-exists`, Item (II) (`main.tex` 3836-3860).

* `StrictMonotoneHG D`: Assumption 1⁺ (`onH.strict-monotone`, `main.tex` 599-603), the inequality
  of `Data.monotone_HG` being strict whenever the two densities differ. **New definition**, mirrors
  `TimeDependentMFGChallenge.HypothesisSemiStrictMonotone.strict`.
* `unique_density_of_tested`: given two MFG-solutions `(m₁,u₁)` and `(m₂,u₂)` for the same data and
  the two tested inequalities of Lemma `lem:upsilontest-wo-mintegr` (each solution tested against
  the other's value function, `main.tex` 3840-3850), `m₁ = m₂` almost everywhere.

The two tested inequalities are **hypotheses of this lemma**; they are the conclusion of Lemma
`lem:upsilontest-wo-mintegr` (`main.tex` 3790-3830), which is not proved in this package (it needs
the one-sided mollification of Step 2, with a different terminal correction). So this file proves
only the algebraic last step: sum the two inequalities, use the Hamilton-Jacobi equality and
inequality, then monotonicity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Unique

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- Assumption 1⁺ (`onH.strict-monotone`): the monotonicity inequality of `Data.monotone_HG` is
strict whenever `m₁ ≠ m₂` (the momenta may coincide). -/
def StrictMonotoneHG : Prop :=
  ∀ᵐ z ∂cylinderMeasure d T, ∀ (p₁ p₂ : E d) (m₁ m₂ : ℝ≥0), m₁ ≠ m₂ →
    0 < (-D.H z p₁ m₁ + D.H z p₂ m₂) * ((m₁ : ℝ) - m₂) +
      inner ℝ ((m₁ : ℝ) • D.G z p₁ m₁ - (m₂ : ℝ) • D.G z p₂ m₂) (p₁ - p₂)

variable {m₁ m₂ u₁ u₂ : Q d → ℝ} {gr₁ gr₂ : Q d → E d} {τ₁ τ₂ : SignedMeasure (Q d)}
  {a₁ a₂ bT₁ bT₂ : UnitAddTorus (Fin d) → ℝ}

/-- **The last step of `maximal-u-exists` (II)** (`main.tex` 3836-3860). For two MFG-solutions of
the same problem, if each is tested against the other's value function as in Lemma
`lem:upsilontest-wo-mintegr`, namely
`∫ m₀ (a₂ - a₁) ≤ ∫ m₁ (-(u₂ - u₁)_t^ac + D_pH(Du₁,m₁)·D(u₂ - u₁))` and the same with the indices
exchanged, then `m₁ = m₂` almost everywhere, by semi-strict monotonicity. -/
theorem unique_density_of_tested (hstrict : StrictMonotoneHG D)
    (h₁ : IsMFGSolutionCyl D m₁ u₁ gr₁ τ₁ a₁ bT₁) (h₂ : IsMFGSolutionCyl D m₂ u₂ gr₂ τ₂ a₂ bT₂)
    (i₁ : Integrable (transportIntegrand (T := T) D m₁ gr₁ τ₁ gr₂ τ₂ gr₁) (cylinderMeasure d T))
    (i₂ : Integrable (transportIntegrand (T := T) D m₂ gr₂ τ₂ gr₁ τ₁ gr₂) (cylinderMeasure d T))
    (t₁ : (∫ x, D.m₀ x * (a₂ x - a₁ x) ∂torusMeasure d) ≤
      ∫ z, transportIntegrand (T := T) D m₁ gr₁ τ₁ gr₂ τ₂ gr₁ z ∂cylinderMeasure d T)
    (t₂ : (∫ x, D.m₀ x * (a₁ x - a₂ x) ∂torusMeasure d) ≤
      ∫ z, transportIntegrand (T := T) D m₂ gr₂ τ₂ gr₁ τ₁ gr₂ z ∂cylinderMeasure d T) :
    ∀ᵐ z ∂cylinderMeasure d T, m₁ z = m₂ z := by
  set ρ := cylinderMeasure d T with hρ
  set f : Q d → ℝ := fun z => transportIntegrand (T := T) D m₁ gr₁ τ₁ gr₂ τ₂ gr₁ z +
    transportIntegrand (T := T) D m₂ gr₂ τ₂ gr₁ τ₁ gr₂ z with hf
  have hfi : Integrable f ρ := i₁.add i₂
  -- the sum of the two initial terms vanishes
  have hsum : (∫ x, D.m₀ x * (a₂ x - a₁ x) ∂torusMeasure d) +
      (∫ x, D.m₀ x * (a₁ x - a₂ x) ∂torusMeasure d) = 0 := by
    rw [← integral_add]
    · have h : (fun x => D.m₀ x * (a₂ x - a₁ x) + D.m₀ x * (a₁ x - a₂ x)) = fun _ => 0 := by
        funext x
        ring
      rw [h]
      simp
    · exact integrable_m₀_mul D (h₂.traces.2.2.1.sub h₁.traces.2.2.1)
    · exact integrable_m₀_mul D (h₁.traces.2.2.1.sub h₂.traces.2.2.1)
  have hfint : 0 ≤ ∫ z, f z ∂ρ := by
    have := integral_add i₁ i₂
    rw [hf]
    linarith
  -- the monotonicity expression
  set Mon : Q d → ℝ := fun z =>
    (-D.H z (gr₁ z) (Real.toNNReal (m₁ z)) + D.H z (gr₂ z) (Real.toNNReal (m₂ z))) *
        (m₁ z - m₂ z) +
      inner ℝ (m₁ z • D.G z (gr₁ z) (Real.toNNReal (m₁ z)) -
        m₂ z • D.G z (gr₂ z) (Real.toNNReal (m₂ z))) (gr₁ z - gr₂ z) with hMon
  have hle : ∀ᵐ z ∂ρ, f z ≤ -Mon z := by
    filter_upwards [h₁.density_nonneg, h₂.density_nonneg, h₁.hj_le, h₂.hj_le, h₁.hj_eq,
      h₂.hj_eq] with z hm1 hm2 hl1 hl2 he1 he2
    have e1 : m₁ z * (-(τ₁.rnDeriv ρ z) + D.H z (gr₁ z) (Real.toNNReal (m₁ z))) = 0 := by
      rcases hm1.lt_or_eq with h | h
      · rw [he1 h, mul_zero]
      · rw [← h, zero_mul]
    have e2 : m₂ z * (-(τ₂.rnDeriv ρ z) + D.H z (gr₂ z) (Real.toNNReal (m₂ z))) = 0 := by
      rcases hm2.lt_or_eq with h | h
      · rw [he2 h, mul_zero]
      · rw [← h, zero_mul]
    have c1 := mul_nonneg hm1 (neg_nonneg.2 hl2)
    have c2 := mul_nonneg hm2 (neg_nonneg.2 hl1)
    simp only [hf, hMon, transportIntegrand, inner_sub_right, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    nlinarith [e1, e2, c1, c2]
  have hMon_nn : ∀ᵐ z ∂ρ, 0 ≤ Mon z := by
    filter_upwards [h₁.density_nonneg, h₂.density_nonneg,
      (D.monotone_HG : ∀ᵐ z ∂cylinderMeasure d T, _)] with z hm1 hm2 hmon
    have := hmon (gr₁ z) (gr₂ z) (Real.toNNReal (m₁ z)) (Real.toNNReal (m₂ z))
    simpa only [hMon, Real.coe_toNNReal _ hm1, Real.coe_toNNReal _ hm2] using this
  -- `f = 0` almost everywhere
  have hfneg : 0 ≤ᵐ[ρ] fun z => -f z := by
    filter_upwards [hle, hMon_nn] with z h1 h2
    simp only [Pi.zero_apply]
    linarith
  have hfzero : ∫ z, -f z ∂ρ = 0 := by
    have h1 : 0 ≤ ∫ z, -f z ∂ρ := integral_nonneg_of_ae hfneg
    rw [integral_neg] at h1 ⊢
    linarith
  have hf0 := (integral_eq_zero_iff_of_nonneg_ae hfneg hfi.neg).1 hfzero
  filter_upwards [hf0, hle, hMon_nn, hstrict, h₁.density_nonneg, h₂.density_nonneg] with
    z h0 h1 h2 h3 hm1 hm2
  by_contra hne
  have hne' : Real.toNNReal (m₁ z) ≠ Real.toNNReal (m₂ z) := by
    intro h
    exact hne (by
      have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
      simpa only [Real.coe_toNNReal _ hm1, Real.coe_toNNReal _ hm2] using this)
  have hpos : 0 < Mon z := by
    have := h3 (gr₁ z) (gr₂ z) _ _ hne'
    simpa only [hMon, Real.coe_toNNReal _ hm1, Real.coe_toNNReal _ hm2] using this
  have h0' : -f z = 0 := h0
  linarith

end Unique

end

end Papers.GomesUcer2026
