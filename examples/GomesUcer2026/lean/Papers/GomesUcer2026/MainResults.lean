/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIMax
import Papers.GomesUcer2026.MainResultsEnlarge
import Papers.GomesUcer2026.UniquenessMain
import Papers.GomesUcer2026.RegExistWeak

/-!
# The third and fourth theorems of Gomes and Üçer on the periodic cylinder model

* `maximal_mfg_solutions`: Theorem `maximal-u-exists` (`main.tex` 405-418), parts (I) and (II)
  together, each under its own hypotheses.
  (I) is `maximal_u_exists` (`MaximalIMax`); (II) is `unique_density` (`UniquenessMain`) stated on
  the classes: if `𝒰(m₁)` and `𝒰(m₂)` are nonempty then `m₁ = m₂` almost everywhere.
* `strong_exists`: Corollary `strong.exists` (`main.tex` 428-442): existence of a pair `(m, u*)`,
  `u* ∈ 𝒰(m)`, that dominates every solution `(m', u')` with the integrability bounds, with the
  equalities of the statement, and uniqueness of that pair (almost everywhere).

`u ∈ ValueClassCyl D m` is the conjunction "`(m,u)` is a solution of Problem `prob.mfg` in the sense
of Definition `def.strong.sol`" and "`(m,u)` satisfies `integrability.further.m`, `...du`, `...ut`,
`...mdu`, `...H`".

Hypotheses (tacit in the paper, stated here): `1 ≤ D.C` (Assumption 6 gives Assumptions 3-5 only
when `1 ≤ D.C`; the paper "redefines `C`"). The statement of Corollary `strong.exists` lists
Assumption 1⁺ (`StrictMonotoneHG D`), the power growth (a field of `Data`), Assumption 6
(`TripleDeviation D`) and one of the lower bounds (`Alternative D`).

Proof of `strong_exists` (the paper's, `main.tex` 428-442 and the remark `main.tex` 758-845):
Assumption 6 gives Assumptions 3, 4, 5 (`densityDeviationWith_of_tripleDeviation`,
`remedyBound_of_tripleDeviation`, `highestOrderFree_of_tripleDeviation`). Weak existence
(`weak_exists`, applied to `D.enlarge C'` because the fifth bound of `weak_exists` is proved with
the structural constant) and `weak_is_strong` give a solution `(m, u)` with the five bounds, so
`𝒰(m) ≠ ∅`. Part (I) gives `u*`. If `u' ∈ 𝒰(m')`, then `m' = m` a.e. by part (II), hence `u' ∈ 𝒰(m)`
(`valueClass_subset_of_ae_eq`), so `u' ≤ u*` and the two equalities hold by the characterisation of
`𝒰(m)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D in
/-- **Theorem `maximal-u-exists`, part (II)** on the classes: two densities with nonempty `𝒰`
agree almost everywhere. -/
theorem unique_density_classes (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C)
    (hstrict : StrictMonotoneHG D) {m₁ m₂ : Q d → ℝ} (h₁ : (ValueClassCyl D m₁).Nonempty)
    (h₂ : (ValueClassCyl D m₂).Nonempty) : ∀ᵐ z ∂cylinderMeasure d T, m₁ z = m₂ z := by
  obtain ⟨u₁, gr₁, τ₁, a₁, bT₁, hs₁, f₁, g₁⟩ := h₁
  obtain ⟨u₂, gr₂, τ₂, a₂, bT₂, hs₂, f₂, g₂⟩ := h₂
  exact unique_density D hA6 hC1 hstrict hs₁ hs₂ f₁ f₂ g₁ g₂

include D in
/-- **Theorem `maximal-u-exists`** (`main.tex` 405-418), parts (I) and (II). -/
theorem maximal_mfg_solutions :
    (HighestOrderFree D → RemedyBound D → (∃ C' : ℝ, 0 < C' ∧ DensityDeviationWith D C') →
      ∀ m : Q d → ℝ, (ValueClassCyl D m).Nonempty →
      ∃ ustar ∈ ValueClassCyl D m,
        (∀ u ∈ SubsolutionClassCyl D m, ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ustar z) ∧
        (∀ u : Q d → ℝ, u ∈ ValueClassCyl D m ↔
          (u ∈ SubsolutionClassCyl D m ∧ (∀ᵐ z ∂cylinderMeasure d T, 0 < m z → u z = ustar z) ∧
            ∀ a a' bT bT' : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T u a bT →
              HasTimeTraces T ustar a' bT' → ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a x = a' x)) ∧
        (∀ ustar' ∈ ValueClassCyl D m,
          (∀ u ∈ SubsolutionClassCyl D m, ∀ᵐ z ∂cylinderMeasure d T, u z ≤ ustar' z) →
            ustar' =ᵐ[cylinderMeasure d T] ustar)) ∧
    (TripleDeviation D → 1 ≤ D.C → StrictMonotoneHG D → ∀ m₁ m₂ : Q d → ℝ,
      (ValueClassCyl D m₁).Nonempty → (ValueClassCyl D m₂).Nonempty →
        ∀ᵐ z ∂cylinderMeasure d T, m₁ z = m₂ z) :=
  ⟨fun hF hRem hdev m hne => maximal_u_exists D hF hRem hdev hne,
    fun hA6 hC1 hstrict m₁ m₂ h₁ h₂ => unique_density_classes D hA6 hC1 hstrict h₁ h₂⟩

include D in
/-- **Corollary `strong.exists`** (`main.tex` 428-442). -/
theorem strong_exists (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C) (hstrict : StrictMonotoneHG D)
    (hAB : Alternative D) :
    ∃ m u : Q d → ℝ, u ∈ ValueClassCyl D m ∧
      (∀ m' u' : Q d → ℝ, u' ∈ ValueClassCyl D m' →
        (∀ᵐ z ∂cylinderMeasure d T, m' z = m z) ∧
        (∀ᵐ z ∂cylinderMeasure d T, u' z ≤ u z) ∧
        (∀ᵐ z ∂cylinderMeasure d T, 0 < m z → u' z = u z) ∧
        (∀ a a' bT bT' : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T u' a bT →
          HasTimeTraces T u a' bT' → ∀ᵐ x ∂torusMeasure d, 0 < D.m₀ x → a x = a' x)) ∧
      (∀ m₂ u₂ : Q d → ℝ, u₂ ∈ ValueClassCyl D m₂ →
        (∀ m' u' : Q d → ℝ, u' ∈ ValueClassCyl D m' →
          (∀ᵐ z ∂cylinderMeasure d T, m' z = m₂ z) ∧
          (∀ᵐ z ∂cylinderMeasure d T, u' z ≤ u₂ z)) →
        (∀ᵐ z ∂cylinderMeasure d T, m₂ z = m z) ∧ ∀ᵐ z ∂cylinderMeasure d T, u₂ z = u z) := by
  obtain ⟨hR⟩ := highestOrderFree_of_tripleDeviation D hA6 hC1
  have hRem := remedyBound_of_tripleDeviation D hA6 hC1
  have hdev := densityDeviationWith_of_tripleDeviation D hA6 hC1
  -- weak existence for the enlarged constant, then `weak_is_strong`
  obtain ⟨C', hC', hdevC⟩ := hdev
  set C'' : ℝ := max D.C C' with hC''
  have hle : D.C ≤ C'' := le_max_left _ _
  set D' : Data d T α β b g := D.enlarge C'' hle with hD'
  have hdev' : DensityDeviation D' := densityDeviationWith_mono hdevC (le_max_right _ _)
  obtain ⟨m, u, gr, τ, a, bT, hvi, h4, h5⟩ := weak_exists D' hAB
  have h5' := h5 hdev'
  have hsol : IsMFGSolutionCyl D m u gr τ a bT := weak_is_strong D hR hvi h4 h5'
  have hmem : u ∈ ValueClassCyl D m := ⟨gr, τ, a, bT, hsol, h4, h5'⟩
  obtain ⟨ustar, hustar, hdom, hchar, huniq⟩ :=
    maximal_u_exists D hR hRem ⟨C', hC', hdevC⟩ ⟨u, hmem⟩
  have hsub : ∀ m' u' : Q d → ℝ, u' ∈ ValueClassCyl D m' → u' ∈ ValueClassCyl D m :=
    fun m' u' hu' =>
    valueClass_subset_of_ae_eq D
      (unique_density_classes D hA6 hC1 hstrict ⟨u', hu'⟩ ⟨u, hmem⟩) hu'
  refine ⟨m, ustar, hustar, fun m' u' hu' => ?_, fun m₂ u₂ hu₂ hprop => ?_⟩
  · have hmm : ∀ᵐ z ∂cylinderMeasure d T, m' z = m z :=
      unique_density_classes D hA6 hC1 hstrict ⟨u', hu'⟩ ⟨u, hmem⟩
    have hu'm := hsub m' u' hu'
    obtain ⟨-, h1, h2⟩ := (hchar u').1 hu'm
    exact ⟨hmm, hdom u' (valueClass_subset D m hu'm), h1, h2⟩
  · -- uniqueness of the pair
    obtain ⟨hm1, hu1⟩ := hprop m ustar hustar
    refine ⟨hm1.mono fun z hz => hz.symm, ?_⟩
    have hu₂m := hsub m₂ u₂ hu₂
    have h3 := hdom u₂ (valueClass_subset D m hu₂m)
    filter_upwards [hu1, h3] with z h1 h2
    exact le_antisymm h2 h1

end Main

end

end Papers.GomesUcer2026
