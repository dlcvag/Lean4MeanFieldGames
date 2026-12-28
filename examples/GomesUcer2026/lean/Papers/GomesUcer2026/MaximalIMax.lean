/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStable
import Papers.GomesUcer2026.MaximalIValue2
import Papers.GomesUcer2026.MaximalLub

/-!
# Theorem `maximal-u-exists`, part (I): the maximal element of `𝒰(m)`

Gomes and Üçer, Theorem `maximal-u-exists`, part (I) (`main.tex` 405-418, proof `main.tex`
3260-3345).

* `isMFGSolutionCyl_of_eq_on_support_rev`: the converse half of the characterisation
  (`main.tex` 3318-3345): a subsolution `u ≤ u*` equal to the MFG-solution `u*` on `{m > 0}`, with
  the same initial trace on `{m₀ > 0}`, is an MFG-solution. By the locality of the absolutely
  continuous part and the gradient for BV functions, every term multiplied by `m` is unchanged.
* `maximal_u_exists`: `exists_max_element` with `U = 𝒰(m)`, `S = 𝒮(m)`: the bound
  `exists_bound_subsolutionClass`, closure under `max` with a subsolution (`max_mem_valueClass`) and
  under monotone limits (`valueClass_limit`, `strong-ae-stable`); uniqueness of the maximal element
  almost everywhere; the characterisation of `𝒰(m)` by `hjb_sub_under_value` and the converse.

`m ≥ 0` and `m ∈ L^β` are not hypotheses: they are consequences of `𝒰(m) ≠ ∅`.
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

section Rev

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **The converse half of the characterisation of `𝒰(m)`** (`main.tex` 3318-3345): the MFG-solution
`u*` dominates the subsolution `u`; if `u = u*` on `{m > 0}` and the initial traces agree on
`{m₀ > 0}`, then `(m, u)` is an MFG-solution with the data of `u`. -/
theorem isMFGSolutionCyl_of_eq_on_support_rev {u ustar : Q d → ℝ} {gr gr' : Q d → E d}
    {τ τ' : SignedMeasure (Q d)} {a a' bT bT' : UnitAddTorus (Fin d) → ℝ}
    (hsol : IsMFGSolutionCyl D m ustar gr τ a bT)
    (hBV' : HasAnisotropicBV T u gr' τ') (htr' : HasTimeTraces T u a' bT')
    (hsing' : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ'.singularPart (cylinderMeasure d T) A)
    (hj' : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ'.rnDeriv (cylinderMeasure d T) z) + D.H z (gr' z) (Real.toNNReal (m z)) ≤ 0)
    (hterm' : ∀ᵐ x ∂torusMeasure d, bT' x ≤ terminalValue D x)
    (hord : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ustar z)
    (heq : ∀ᵐ z ∂cylinderMeasure d T, 0 < m z → u z = ustar z)
    (heq0 : ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a x = a' x) :
    IsMFGSolutionCyl D m u gr' τ' a' bT' := by
  set μ := cylinderMeasure d T with hμ
  have hm0 := hsol.density_nonneg
  have hmeas : AEMeasurable m μ := hsol.density_integrable.aestronglyMeasurable.aemeasurable
  have hA : NullMeasurableSet {z | 0 < m z} μ :=
    nullMeasurableSet_lt aemeasurable_const hmeas
  have hloc := HasAnisotropicBV.locality_of_le hBV' hsol.value_bv hord hA heq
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
    have h3 := h1 h2
    rw [(hz h2).1, (hz h2).2] at h3
    exact h3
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

end Rev

section Max

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D in
/-- **Theorem `maximal-u-exists`, part (I)** (`main.tex` 405-418). -/
theorem maximal_u_exists (hF : HighestOrderFree D) (hRem : RemedyBound D)
    (hdev : ∃ C' : ℝ, 0 < C' ∧ DensityDeviationWith D C') {m : Q d → ℝ} (hne : (ValueClassCyl D m).Nonempty) :
    ∃ ustar ∈ ValueClassCyl D m,
      (∀ u ∈ SubsolutionClassCyl D m, ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ustar z) ∧
      (∀ u : Q d → ℝ, u ∈ ValueClassCyl D m ↔
        (u ∈ SubsolutionClassCyl D m ∧ (∀ᵐ z ∂cylinderMeasure d T, 0 < m z → u z = ustar z) ∧
          ∀ a a' bT bT' : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T u a bT →
            HasTimeTraces T ustar a' bT' → ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a x = a' x)) ∧
      (∀ ustar' ∈ ValueClassCyl D m,
        (∀ u ∈ SubsolutionClassCyl D m, ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ustar' z) →
          ustar' =ᵐ[cylinderMeasure d T] ustar) := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨gr0, τ0, a0, bT0, hsol0, h40, h50⟩ := hu0
  have hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := h40.1
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := hsol0.density_nonneg
  have hne' : (ValueClassCyl D m).Nonempty := ⟨u0, gr0, τ0, a0, bT0, hsol0, h40, h50⟩
  obtain ⟨B, hB⟩ := exists_bound_subsolutionClass (D := D) hm hm0
  obtain ⟨ustar, hustar, hdom⟩ := exists_max_element (μ := cylinderMeasure d T)
    (ValueClassCyl D m) (SubsolutionClassCyl D m) (valueClass_subset D m) hne'
    (fun s hs => by
      obtain ⟨gr, τ, a, bT, hBV, -⟩ := hs
      exact hBV.2.1.aestronglyMeasurable.aemeasurable)
    ⟨B, hB⟩
    (fun u hu s hs => max_mem_valueClass D hF hu hs)
    (fun v w hv hmono hlim => valueClass_limit D hF hRem hdev hv hmono hlim)
  refine ⟨ustar, hustar, hdom, fun u => ⟨fun hu => ?_, fun ⟨hS, heq, htr⟩ => ?_⟩, ?_⟩
  · -- `⊆`: `hjb-sub-under-value` with `ũ = u*`
    have hord := hdom u (valueClass_subset D m hu)
    obtain ⟨h1, h2, -⟩ := hjb_sub_under_value D hF hu (valueClass_subset D m hustar) hord
    exact ⟨valueClass_subset D m hu, h1, h2⟩
  · -- `⊇`: locality
    obtain ⟨gr, τ, a, bT, hsol, h4, h5⟩ := hustar
    obtain ⟨gr', τ', a', bT', hBV', htr', h4', h5', hsing', hj', hterm'⟩ := hS
    refine ⟨gr', τ', a', bT', isMFGSolutionCyl_of_eq_on_support_rev D hsol hBV' htr' hsing' hj'
      hterm' (hdom u ⟨gr', τ', a', bT', hBV', htr', h4', h5', hsing', hj', hterm'⟩) heq ?_,
      h4', h5'⟩
    have := htr a' a bT' bT htr' hsol.traces
    filter_upwards [this] with x hx hpos
    exact (hx hpos).symm
  · -- uniqueness
    intro ustar' hustar' hdom'
    have h1 := hdom ustar' (valueClass_subset D m hustar')
    have h2 := hdom' ustar (valueClass_subset D m hustar)
    filter_upwards [h1, h2] with z a b
    exact le_antisymm a b

end Max

end

end Papers.GomesUcer2026
