/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalISubUnder
import Papers.GomesUcer2026.MaximalIValue
import Papers.GomesUcer2026.MaximalMax

/-!
# `hjb-sub-under-value` and `max-of-subsolutions` (second statement)

Gomes and Üçer, Lemma `lem:hjb-sub-under-value` (`main.tex` 3113-3202) and Lemma
`max-of-subsolutions` (`main.tex` 3203-3258): the combination of `sub_under_value_eq`
(`MaximalISubUnder`) and `isMFGSolutionCyl_of_eq_on_support` (`MaximalIValue`), and the closure of
`𝒰(m)` under `max` with an element of `𝒮(m)`.

`m ≥ 0` a.e. is tacit in the paper; for `𝒰(m)` it is part of `IsMFGSolutionCyl`.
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

section Combination

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **Lemma `lem:hjb-sub-under-value`** (`main.tex` 3113-3202) on the classes: for `u ∈ 𝒰(m)`,
`ũ ∈ 𝒮(m)` with `ũ ≥ u` almost everywhere, `ũ = u` a.e. on `{m>0}`, the initial traces agree a.e.
on `{m₀>0}`, and `ũ ∈ 𝒰(m)`. Assumption 5 (`HighestOrderFree`) is the only hypothesis on `D`. -/
theorem hjb_sub_under_value (hF : HighestOrderFree D) {u ũ : Q d → ℝ}
    (hu : u ∈ ValueClassCyl D m) (hũ : ũ ∈ SubsolutionClassCyl D m)
    (hord : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ũ z) :
    (∀ᵐ z ∂cylinderMeasure d T, 0 < m z → u z = ũ z) ∧
      (∀ a a' bT bT' : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T u a bT →
        HasTimeTraces T ũ a' bT' → ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a x = a' x) ∧
      ũ ∈ ValueClassCyl D m := by
  obtain ⟨gr, τ, a, bT, hsol, h4, h5⟩ := hu
  obtain ⟨gr', τ', a', bT', hBV', htr', h4', h5', hsing', hj', hterm'⟩ := hũ
  obtain ⟨h1, h2⟩ := sub_under_value_eq D hF hsol h4 h5 hBV' htr' h4' h5' hsing' hj' hterm' hord
  have h3 : ∀ a₀ a₀' bT₀ bT₀' : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T u a₀ bT₀ →
      HasTimeTraces T ũ a₀' bT₀' → ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a₀ x = a₀' x := by
    intro a₀ a₀' bT₀ bT₀' t1 t2
    obtain ⟨e1, -⟩ := hasTimeTraces_unique t1 hsol.traces
    obtain ⟨e2, -⟩ := hasTimeTraces_unique t2 htr'
    filter_upwards [e1, e2, h2] with x e1 e2 h hx
    rw [e1, e2]; exact h hx
  exact ⟨h1, h3, gr', τ', a', bT',
    isMFGSolutionCyl_of_eq_on_support D hsol hBV' htr' hsing' hj' hterm' hord h1 h2, h4', h5'⟩

include D in
/-- **`max-of-subsolutions`, second statement** (`main.tex` 3257-3258): `u₁ ∈ 𝒰(m)` and
`u₂ ∈ 𝒮(m)` give `max(u₁,u₂) ∈ 𝒰(m)`. -/
theorem max_mem_valueClass (hF : HighestOrderFree D) {u₁ u₂ : Q d → ℝ}
    (hu₁ : u₁ ∈ ValueClassCyl D m) (hu₂ : u₂ ∈ SubsolutionClassCyl D m) :
    (fun z => max (u₁ z) (u₂ z)) ∈ ValueClassCyl D m := by
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := by
    obtain ⟨gr, τ, a, bT, hsol, -, -⟩ := hu₁
    exact hsol.density_nonneg
  have hS := max_mem_subsolutionClass D hm0 (valueClass_subset D m hu₁) hu₂
  exact (hjb_sub_under_value D hF hu₁ hS (Eventually.of_forall fun z => le_max_left _ _)).2.2

end Combination

end

end Papers.GomesUcer2026
