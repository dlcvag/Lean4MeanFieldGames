# Proposal: ABGU-OPERATOR-MONOTONE

Namespace `RankingMFPChallenge.Existence`, file `Existence/Monotone.lean`. Standing variables:
`H DpH m₀ mT T ε q`, `[Fact (1 ≤ ENNReal.ofReal q)]`, `hH : HypothesisH H DpH`,
`hdata : HypothesisData m₀ mT`, `hg : HypothesisLGrowth H`, `hT : 0 < T`,
`hq : hg.l + 1 ≤ q`, `hε : 0 < ε`.

1. `perspPart_monotone` (Prop. 3.14, l. 1119-1134, perspective part; pointwise route, agreed
   deviation): for `w₁ w₂ ∈ M₀⁺`, `0 ≤ ⟨𝒜_F̃ w₁ - 𝒜_F̃ w₂, w₁ - w₂⟩`.
   Signature: `(hH) (hdata) (hg) (hT) (hq) (hε) {w₁ w₂ : W hT (ofReal q)}
   (hw₁ : w₁ ∈ admissibleSet T hT (ofReal q) m₀ mT) (hw₂ : ...) :
   0 ≤ (perspPart H hT m₀ mT (one_lt_of_growth hg hq) ε w₁ - perspPart ... w₂) (w₁ - w₂)`.
2. `rankPart_apply_sub_self`, `rankPart_monotone` (l. 1136-1142): for all `w₁ w₂ : W`,
   `(rankPart ... w₁ - rankPart ... w₂) (w₁ - w₂) = 0` (resp. `0 ≤`).
3. `regPart_monotone` (l. 1143-1151): `(hT) (hq : 1 < q) (hε : 0 ≤ ε) (w₁ w₂ : W)`,
   `0 ≤ (regPart hT hq ε w₁ - regPart hT hq ε w₂) (w₁ - w₂)`.
4. `regOperator_isMonotone` (Prop. 3.14): `IsMonotoneOperator (admissibleSet T hT (ofReal q) m₀ mT)
   (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε)`.

Helpers: `Wt_sub_ae`, `Wx_sub_ae`, `Wv_sub_ae` (the coordinate maps are a.e. additive),
`perspPart_apply`, `rankPart_apply` (integral formulas).
