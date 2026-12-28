/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.OperatorCalculus
import AnalysisBase.Sobolev.RectangleRegularizer
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Monotone

/-!
# Coercivity of the regularized operator `A_ε` on `M₀⁺`

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Proposition 3.15
(`Coercivity theorem`, lines 1155-1171): `A_ε` is coercive on `M₀⁺`.

As in the paper, `A_ε = (𝒜_F̃ + 𝒜_g) + ε 𝒜_reg`, where the first summand is monotone on `M₀⁺`
(`ABGU-OPERATOR-MONOTONE`) and `𝒜_reg` is the `q`-Laplacian regularizer, coercive by
`RectW1p0.isCoerciveOperator_regularizer`; Lemma 3.2 (`coercivity_lemma`) is the library's
`IsMonotoneOperator.add_smul_coercive`.

The statement is the library's `IsCoerciveOperator`, `(A v - A v₀)(v - v₀) / ‖v‖ → ∞` along `M₀⁺`
for some `v₀ ∈ M₀⁺`, which differs from the paper's `coercive` (line 855) by a bounded term.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.Monotone
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section Coercive

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- Splitting `A_ε` as `(𝒜_F̃ + 𝒜_g) + ε • regularizer` (`Split_operator`, line 1065). -/
theorem coer_regOperator_eq_add_smul (H : ℝ → ℝ → ℝ) (hT : 0 < T) (m₀ mT : ℝ → ℝ)
    (hq : 1 < q) (ε : ℝ) :
    regOperator H hT m₀ mT hq ε =
      (fun w : W hT (ENNReal.ofReal q) => perspPart H hT m₀ mT hq ε w + rankPart hT m₀ mT hq w) +
        ε • RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq := by
  funext w
  simp only [regOperator_eq, Pi.add_apply, Pi.smul_apply, regPart]

/-- **Proposition 3.15** (`Coercivity theorem`, lines 1155-1171): `A_ε` is coercive on `M₀⁺`, in
the sense of `AnalysisBase.Monotone.IsCoerciveOperator`. -/
theorem regOperator_isCoercive (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    IsCoerciveOperator (admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
      (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε) := by
  rw [coer_regOperator_eq_add_smul]
  refine IsMonotoneOperator.add_smul_coercive hε ?_ ?_
  · intro w₁ hw₁ w₂ hw₂
    simp only [add_sub_add_comm, ContinuousLinearMap.add_apply]
    exact add_nonneg (perspPart_monotone hH hdata hg hT hq hε hw₁ hw₂)
      (rankPart_monotone hdata hg hT hq w₁ w₂)
  · exact RectW1p0.isCoerciveOperator_regularizer (one_lt_of_growth hg hq)
      ⟨0, zero_mem_admissibleSet hT _ hdata⟩

end Coercive

end RankingMFPChallenge.Existence
end
