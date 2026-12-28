/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalDefs
import Papers.GomesUcer2026.StrongDefs
import AnalysisBase.BoundedVariation.CylinderBVLocalMax

/-!
# `hjb-sub-under-value` and the second statement of `max-of-subsolutions`

Gomes and Üçer, Lemma `lem:hjb-sub-under-value` (`main.tex` 3113-3202) and Lemma
`max-of-subsolutions` (`main.tex` 3203-3258), the second statement.

* `isMFGSolutionCyl_of_eq_on_support`: the last step of the proof of `hjb-sub-under-value`
  (`main.tex` 3186-3202). If `u` is an MFG-solution, `ũ ≥ u` is a subsolution (same bounds), and
  `ũ = u` a.e. on `{m > 0}`, `ũ(0) = u(0)` a.e. on `{m₀ > 0}`, then `(m, ũ)` is an MFG-solution
  with the derivative data of `ũ`. By the locality of the a.c. part and of the gradient
  (`HasAnisotropicBV.locality_of_le`), every term multiplied by `m` is unchanged. This is also the
  converse direction of the characterisation of `𝒰(m)` in part (I).

The combination with `sub_under_value_eq` (`MaximalISubUnder`) into `hjb_sub_under_value` and
`max_mem_valueClass` cannot be compiled yet: `MaximalISubUnder` and this file import two library
modules that declare the same name (see `docs/proposals/GU-MAXIMAL-U-6.md`, section 6).

`m ≥ 0` is tacit in the paper and in the class definition; here it is part of `IsMFGSolutionCyl`.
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

section Value

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **The last step of `hjb-sub-under-value`** (`main.tex` 3186-3202): an MFG-solution `u`, a
subsolution `ũ ≥ u` with the same bounds, equal to `u` on `{m > 0}` and with equal initial trace on
`{m₀ > 0}`, give the MFG-solution `(m, ũ)` with the data of `ũ`. -/
theorem isMFGSolutionCyl_of_eq_on_support {u ũ : Q d → ℝ} {gr gr' : Q d → E d}
    {τ τ' : SignedMeasure (Q d)} {a a' bT bT' : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (hBV' : HasAnisotropicBV T ũ gr' τ') (htr' : HasTimeTraces T ũ a' bT')
    (hsing' : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ'.singularPart (cylinderMeasure d T) A)
    (hj' : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ'.rnDeriv (cylinderMeasure d T) z) + D.H z (gr' z) (Real.toNNReal (m z)) ≤ 0)
    (hterm' : ∀ᵐ x ∂torusMeasure d, bT' x ≤ terminalValue D x)
    (hord : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ũ z)
    (heq : ∀ᵐ z ∂cylinderMeasure d T, 0 < m z → u z = ũ z)
    (heq0 : ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a x = a' x) :
    IsMFGSolutionCyl D m ũ gr' τ' a' bT' := by
  set μ := cylinderMeasure d T with hμ
  have hm0 := hsol.density_nonneg
  have hmeas : AEMeasurable m μ := hsol.density_integrable.aestronglyMeasurable.aemeasurable
  have hA : NullMeasurableSet {z | 0 < m z} μ :=
    nullMeasurableSet_lt aemeasurable_const hmeas
  have hloc := HasAnisotropicBV.locality_of_le hsol.value_bv hBV' hord hA heq
  -- the terms multiplied by `m` agree
  have hflux : ∀ᵐ z ∂μ, m z • D.G z (gr' z) (Real.toNNReal (m z)) =
      m z • D.G z (gr z) (Real.toNNReal (m z)) := by
    filter_upwards [hloc, hm0] with z hz h0
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [(hz h).2]
  have henergy : ∀ᵐ z ∂μ, m z * (τ'.rnDeriv μ z -
      inner ℝ (D.G z (gr' z) (Real.toNNReal (m z))) (gr' z)) =
      m z * (τ.rnDeriv μ z - inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr z)) := by
    filter_upwards [hloc, hm0] with z hz h0
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [(hz h).1, (hz h).2]
  refine ⟨hsol.density_integrable, hm0, hBV', htr', ?_, ?_, hsing', hj', ?_, ?_, hterm', ?_⟩
  · exact hsol.flux_integrable.congr (hflux.mono fun z hz => hz.symm)
  · exact hsol.energy_integrable.congr (henergy.mono fun z hz => hz.symm)
  · filter_upwards [hloc, hsol.hj_eq] with z hz h1 h2
    rw [(hz h2).1, (hz h2).2]
    exact h1 h2
  · intro φ hφ
    rw [← hsol.transport φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hloc, hm0] with z hz h0
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [(hz h).2]
  · have hRHS : (∫ z, m z * (τ'.rnDeriv μ z + inner ℝ (D.G z (gr' z) (Real.toNNReal (m z)))
        (testGradient D.uT z - gr' z)) ∂μ) =
        ∫ z, m z * (τ.rnDeriv μ z + inner ℝ (D.G z (gr z) (Real.toNNReal (m z)))
          (testGradient D.uT z - gr z)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hloc, hm0] with z hz h0
      rcases h0.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [(hz h).1, (hz h).2]
    have hLHS : (∫ x, D.m₀ x * (terminalValue D x - a' x) ∂torusMeasure d) =
        ∫ x, D.m₀ x * (terminalValue D x - a x) ∂torusMeasure d := by
      refine integral_congr_ae ?_
      filter_upwards [heq0] with x hx
      rcases (D.m₀_nonnegative x).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [hx h]
    rw [hRHS, hLHS]
    exact hsol.energy_ineq

end Value

end

end Papers.GomesUcer2026
