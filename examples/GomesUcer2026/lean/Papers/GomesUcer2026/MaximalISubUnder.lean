/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIConvex
import Papers.GomesUcer2026.StrongIsWeak

/-!
# `hjb-sub-under-value`, step 2: `ũ = u` on `{m > 0}` and `ũ(0) = u(0)` on `{m₀ > 0}`

Gomes and Üçer, Lemma `lem:hjb-sub-under-value` (`main.tex` 3113-3180), first two assertions.
For `u ∈ 𝒰(m)` and `ũ ∈ 𝒮(m)` with `ũ ≥ u` almost everywhere, the test value
`υ = (1-λ) u + λ ũ` (`admissible_timeConvex`) is inserted in the transport inequality
`transport_tested` (Assumption 5, unconditional), with the finite VI-form of the solution from
`strong_is_weak_cyl`. With the Hamilton-Jacobi equality of `u` on `{m>0}`, the inequality of `ũ`
and the tangent inequality of `H(z,·,m)`, the integrand of the transport inequality is
`≤ -λ' m (ũ - u) ≤ 0`, while the left side `λ(0) ∫ m₀ (ũ(0) - u(0))` is `≥ 0` (order of traces,
`HasTimeTraces.le`). Both are therefore `0`.

* `admissible_of_subsolution`: an element of `𝒮(m)` is an admissible test value.
* `sub_under_value_eq`: the two equalities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section SubUnder

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

/-- An element of `𝒮(m)` is an admissible test value (`main.tex` 3122-3126): `Dũ ∈ L^α`,
`ũ_t^s ≥ 0`, `ũ(T) ≤ u_T`, `(-ũ_t^ac + H(Dũ,0))⁺ ∈ L^{β'}` with `ℓ = 0` (`FifthBound`) and the
shifted bound (`FourBounds`). -/
theorem admissible_of_subsolution {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ} (hBV : HasAnisotropicBV T u gr τ)
    (htr : HasTimeTraces T u a bT) (h4 : FourBounds T α β m gr τ)
    (h5 : FifthBound T β D.H gr τ)
    (hsing : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    (hterm : ∀ᵐ x ∂torusMeasure d, bT x ≤ terminalValue D x) :
    AdmissibleBV D m u gr τ a bT := by
  have hβ := D.hβ
  refine ⟨hBV, htr, h4.2.1, hsing, hterm, ⟨fun _ => 0, memLp_const 0, ?_⟩, ?_⟩
  · have := (acPart_of_fifthBound hβ h5).2
    simpa using this
  · obtain ⟨C, hC, hs⟩ := h4.2.2.2
    exact ⟨C, hC, hs⟩

include D in
/-- **`hjb-sub-under-value`: the two equalities** (`main.tex` 3141-3180). -/
theorem sub_under_value_eq (hF : HighestOrderFree D) {u ũ : Q d → ℝ} {gr gr' : Q d → E d}
    {τ τ' : SignedMeasure (Q d)} {a a' bT bT' : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsMFGSolutionCyl D m u gr τ a bT) (h4 : FourBounds T α β m gr τ)
    (h5 : FifthBound T β D.H gr τ)
    (hBV' : HasAnisotropicBV T ũ gr' τ') (htr' : HasTimeTraces T ũ a' bT')
    (h4' : FourBounds T α β m gr' τ') (h5' : FifthBound T β D.H gr' τ')
    (hsing' : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ'.singularPart (cylinderMeasure d T) A)
    (hj' : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ'.rnDeriv (cylinderMeasure d T) z) + D.H z (gr' z) (Real.toNNReal (m z)) ≤ 0)
    (hterm' : ∀ᵐ x ∂torusMeasure d, bT' x ≤ terminalValue D x)
    (hord : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ũ z) :
    (∀ᵐ z ∂cylinderMeasure d T, 0 < m z → u z = ũ z) ∧
      ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a x = a' x := by
  have hvi := strong_is_weak_cyl D hsol h4
  have hm0 := hsol.density_nonneg
  have hmint := hsol.density_integrable
  have hu := admissible_of_weak hvi h4 h5
  have hũ := admissible_of_subsolution D hBV' htr' h4' h5' hsing' hterm'
  have hυ := admissible_timeConvex D hm0 hmint hu hũ lamStep_contDiff
    (fun t => (lamStep_pos t).le) (fun t => (lamStep_lt_one t).le)
    (fun t => (deriv_lamStep_pos t).le) hord
  obtain ⟨hI, hineq⟩ := transport_tested D hF hvi h4 h5 hυ
  set gυ : Q d → E d := fun z => (1 - lamStep z.1) • gr z + lamStep z.1 • gr' z with hgυ
  set τυ : SignedMeasure (Q d) := timeProductMeasure T (fun t => 1 - lamStep t) u τ +
    timeProductMeasure T lamStep ũ τ' with hτυ
  set μ := cylinderMeasure d T with hμ
  have hu₁ : Integrable u μ := hsol.value_bv.2.1
  have hu₂ : Integrable ũ μ := hBV'.2.1
  have hχ1 : ContDiff ℝ 1 (fun t => 1 - lamStep t) := contDiff_const.sub lamStep_contDiff
  -- the pointwise bound `I ≤ -λ' m (ũ - u)`
  have hrn := SignedMeasure.rnDeriv_add (timeProductMeasure T (fun t => 1 - lamStep t) u τ)
    (timeProductMeasure T lamStep ũ τ') μ
  have hpt : ∀ᵐ z ∂μ, transportIntegrand (T := T) D m gr τ gυ τυ gr z ≤
      -(deriv lamStep z.1 * (m z * (ũ z - u z))) := by
    filter_upwards [hrn, timeProductMeasure_rnDeriv (τ := τ) D.hT hχ1 hu₁,
      timeProductMeasure_rnDeriv (τ := τ') D.hT lamStep_contDiff hu₂, hsol.hj_eq, hj',
      H_tangent D, hm0, hord] with z e0 e1 e2 hjeq hjle htan hmz hz
    simp only [transportIntegrand, hτυ, hgυ]
    rw [e0, Pi.add_apply, e1, e2, deriv_const_sub]
    set c := lamStep z.1 with hc
    set c' := deriv lamStep z.1 with hc'
    have hc0 : 0 ≤ c := (lamStep_pos _).le
    have hd : (1 - c) • gr z + c • gr' z - gr z = c • (gr' z - gr z) := by module
    have hX := htan (gr z) (gr' z) (Real.toNNReal (m z))
    rw [hd, inner_smul_right]
    set X := inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr' z - gr z) with hXdef
    set r₁ := τ.rnDeriv μ z
    set r₂ := τ'.rnDeriv μ z
    have key : m z * (r₁ - r₂ + X) ≤ 0 := by
      rcases hmz.eq_or_lt with h | h
      · rw [← h]; simp
      · have h1 := hjeq h
        have : r₁ - r₂ + X ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hmz this
    have hprod := mul_nonneg hc0 (neg_nonneg.2 key)
    have e : m z * (-((1 - c) * r₁ + -c' * u z + (c * r₂ + c' * ũ z) - r₁) + c * X) -
        (-(c' * (m z * (ũ z - u z)))) = c * (m z * (r₁ - r₂ + X)) := by ring
    nlinarith
  -- the integrand is `≤ 0` and its integral is `≥ 0`
  have hnn : ∀ᵐ z ∂μ, transportIntegrand (T := T) D m gr τ gυ τυ gr z ≤ 0 := by
    filter_upwards [hpt, hm0, hord] with z h1 h2 h3
    have := mul_nonneg (deriv_lamStep_pos z.1).le (mul_nonneg h2 (sub_nonneg.2 h3))
    linarith
  obtain ⟨hle, -⟩ := HasTimeTraces.le hsol.traces htr' hord
  have hm₀c : Continuous D.m₀ := D.m₀_continuous
  have ha : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  have ha' : Integrable a' (torusMeasure d) := htr'.2.2.1
  obtain ⟨M, hM⟩ := (isCompact_univ.exists_bound_of_continuousOn hm₀c.continuousOn :)
  have hint0 : Integrable (fun x => D.m₀ x * (a' x - a x)) (torusMeasure d) := by
    refine (ha'.sub ha).bdd_mul hm₀c.aestronglyMeasurable (c := M) ?_
    exact Eventually.of_forall fun x => hM x (mem_univ x)
  have hnn0 : ∀ᵐ x ∂torusMeasure d, 0 ≤ D.m₀ x * (a' x - a x) := by
    filter_upwards [hle] with x hx
    exact mul_nonneg (D.m₀_nonnegative x) (sub_nonneg.2 hx)
  have hlhs : (∫ x, D.m₀ x * ((((1 - lamStep 0) * a x + lamStep 0 * a' x)) - a x)
      ∂torusMeasure d) = lamStep 0 * ∫ x, D.m₀ x * (a' x - a x) ∂torusMeasure d := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [hlhs] at hineq
  have h0 : 0 ≤ ∫ x, D.m₀ x * (a' x - a x) ∂torusMeasure d := integral_nonneg_of_ae hnn0
  have hl0 := lamStep_pos 0
  have hI0 : ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ ≤ 0 :=
    integral_nonpos_of_ae hnn
  have hI1 : 0 ≤ ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ :=
    (mul_nonneg hl0.le h0).trans hineq
  have hI2 : ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ = 0 := le_antisymm hI0 hI1
  have hm0' : ∫ x, D.m₀ x * (a' x - a x) ∂torusMeasure d = 0 := by
    have : lamStep 0 * ∫ x, D.m₀ x * (a' x - a x) ∂torusMeasure d ≤ 0 := hineq.trans hI0
    nlinarith
  refine ⟨?_, ?_⟩
  · -- `I = 0` almost everywhere
    have hz : ∀ᵐ z ∂μ, transportIntegrand (T := T) D m gr τ gυ τυ gr z = 0 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae (f := fun z =>
        -transportIntegrand (T := T) D m gr τ gυ τυ gr z)
        (by filter_upwards [hnn] with z hz; simpa using hz) hI.neg).1
        (by rw [integral_neg, hI2]; simp)
      filter_upwards [h] with z hz
      simpa using hz
    filter_upwards [hz, hpt, hm0, hord] with z h1 h2 h3 h4'
    intro hmpos
    have hl := deriv_lamStep_pos z.1
    have : 0 ≤ deriv lamStep z.1 * (m z * (ũ z - u z)) :=
      mul_nonneg hl.le (mul_nonneg h3 (sub_nonneg.2 h4'))
    have h5 : deriv lamStep z.1 * (m z * (ũ z - u z)) ≤ 0 := by linarith
    have h6 : m z * (ũ z - u z) = 0 := by
      have := le_antisymm h5 this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hl.ne'
      · exact h
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd h hmpos.ne'
    · linarith
  · have hz := (integral_eq_zero_iff_of_nonneg_ae hnn0 hint0).1 hm0'
    filter_upwards [hz] with x hx hx0
    have := (mul_eq_zero.1 (by simpa using hx)).resolve_left hx0.ne'
    linarith

end SubUnder

end

end Papers.GomesUcer2026
