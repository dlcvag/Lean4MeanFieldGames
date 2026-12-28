# Proposal: ABGU-APPROXIMATE-EXISTENCE

## `exists_regOperator_vi` (Corollary 3.17, `approx_existence`, lines 1185-1194)

For `ε > 0` there is `ψ ∈ M₀⁺` with `⟨A_ε ψ, w - ψ⟩ ≥ 0` for all `w ∈ M₀⁺`. The paper's `ε < 1`
is not needed and is not assumed.

```lean
theorem exists_regOperator_vi (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    ∃ ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
        0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε ψ (w - ψ)
```
