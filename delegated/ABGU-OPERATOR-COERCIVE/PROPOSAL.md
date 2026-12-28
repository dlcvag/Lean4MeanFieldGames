# Proposal: ABGU-OPERATOR-COERCIVE

Module `Papers.AlmadehBakaryanGomesUcer2026.Existence.Coercive`, namespace `RankingMFPChallenge.Existence`.

## `coer_regOperator_eq_add_smul` (helper, `Split_operator`, l. 1065)
`A_ε = (𝒜_F̃ + 𝒜_g) + ε • regularizer` as functions `W → W'`.
```lean
theorem coer_regOperator_eq_add_smul (H : ℝ → ℝ → ℝ) (hT : 0 < T) (m₀ mT : ℝ → ℝ)
    (hq : 1 < q) (ε : ℝ) :
    regOperator H hT m₀ mT hq ε =
      (fun w : W hT (ENNReal.ofReal q) => perspPart H hT m₀ mT hq ε w + rankPart hT m₀ mT hq w) +
        ε • RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq
```

## `regOperator_isCoercive` (Proposition 3.15, `Coercivity theorem`, l. 1155-1171)
`A_ε` is coercive on `M₀⁺` (library notion: for some `v₀ ∈ M₀⁺`, `(A v - A v₀)(v - v₀)/‖v‖ → ∞`).
```lean
theorem regOperator_isCoercive (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    IsCoerciveOperator (admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
      (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε)
```
