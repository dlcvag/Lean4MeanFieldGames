/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.VariationalInequality
import AnalysisBase.Sobolev.RectangleZeroReflexive
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Monotone
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Hemicontinuous
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Coercive

/-!
# Existence for the regularized variational inequality

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Corollary 3.17
(`approx_existence`, lines 1185-1194): for `ε > 0` there is `ψ ∈ M₀⁺` with
`⟨A_ε ψ, w - ψ⟩ ≥ 0` for all `w ∈ M₀⁺`.

As in the paper, this applies the existence theorem for monotone, coercive, hemicontinuous
operators on closed convex sets of a reflexive space (the paper's Theorem 3.3, the library's
`AnalysisBase.Monotone.exists_strong_vi`) to `A_ε` on `M₀⁺ ⊆ W^{1,q}_0(Ω)`, using reflexivity of
`W^{1,q}_0(Ω)` (`RectW1p0.reflexive`), closedness and convexity of `M₀⁺`, and Propositions 3.14,
3.15 and 3.16. No restriction `ε < 1` is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.Monotone
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section Approximate

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- **Corollary 3.17** (`approx_existence`, lines 1185-1194): the regularized variational
inequality `⟨A_ε ψ, w - ψ⟩ ≥ 0` for all `w ∈ M₀⁺` has a solution `ψ ∈ M₀⁺`. -/
theorem exists_regOperator_vi (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    ∃ ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
        0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε ψ (w - ψ) := by
  have h1 : 1 < q := one_lt_of_growth hg hq
  have hX : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (W hT (ENNReal.ofReal q))) :=
    RectW1p0.reflexive hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.one_lt_ofReal.2 h1)
      ENNReal.ofReal_ne_top
  have hK : Convex ℝ (admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :=
    convex_admissibleSet T hT _ m₀ mT
  have hC : IsClosed (admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :=
    isClosed_admissibleSet hT _ hdata
  have hM := regOperator_isMonotone hH hdata hg hT hq hε
  have hCo := regOperator_isCoercive hH hdata hg hT hq hε
  have hHe := isHemicontinuousOperator_regOperator_admissibleSet hH hdata hg hT hq hε
  exact exists_strong_vi (K := admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (A := regOperator H hT m₀ mT h1 ε) hX hK hC hM hCo hHe

end Approximate

end RankingMFPChallenge.Existence
end
