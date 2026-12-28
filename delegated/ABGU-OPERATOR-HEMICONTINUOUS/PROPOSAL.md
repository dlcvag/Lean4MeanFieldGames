# Proposal: ABGU-OPERATOR-HEMICONTINUOUS

File: `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Existence/Hemicontinuous.lean`,
namespace `RankingMFPChallenge.Existence`. Common hypotheses: `hH : HypothesisH H DpH`,
`hdata : HypothesisData m₀ mT`, `hg : HypothesisLGrowth H`, `hT : 0 < T`, `hq : hg.l + 1 ≤ q`,
`hε : 0 < ε`, `[Fact (1 ≤ ENNReal.ofReal q)]`.

## Main results (Proposition 3.16, `hemicontinuity`, l. 1173-1181)

1. `isHemicontinuousOperator_regOperator`: `A_ε` is hemicontinuous on every `D ⊆ W`.
```lean
theorem isHemicontinuousOperator_regOperator (hH : HypothesisH H DpH)
    (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) (hε : 0 < ε) (D : Set (W hT (ENNReal.ofReal q))) :
    AnalysisBase.Monotone.IsHemicontinuousOperator D
      (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε)
```
2. `isHemicontinuousOperator_regOperator_admissibleSet`: the same on `M₀⁺`.
```lean
theorem isHemicontinuousOperator_regOperator_admissibleSet (hH : HypothesisH H DpH)
    (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    AnalysisBase.Monotone.IsHemicontinuousOperator
      (admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
      (regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε)
```

## Steps (helpers, prefix `hemi_`)

- `hemi_tendsto_integral_mul`: `g_n → g₀` in `L^{q'}` implies `∫ g_n f → ∫ g₀ f` for `f ∈ L^q`.
- `hemi_growth_real`, `hemi_growth`: `|G(z, a, b)| ≤ c(|a + φ⁰_t|/ε)^p + c`, `0 ≤ p ≤ q-1`, gives
  `|G(z, v)| ≤ K + C‖v‖^{q-1}` a.e. (the paper's dominating function, with `φ⁰_t` bounded on `Ω̄`).
- `hemi_memLp_pair`, `hemi_tendsto_pair`, `hemi_tendsto_nemytskii`: `w_n → w` in `W` gives
  `G(·, ∂_t w_n, ∂_x w_n) → G(·, ∂_t w, ∂_x w)` in `L^{q'}` (library `tendsto_nemytskii`).
- `hemi_continuous_Gj_pairing`, `hemi_continuous_Gm_pairing`, `hemi_continuous_rank_pairing`:
  `w ↦ ∫ G_j ζ_t`, `w ↦ ∫ G_m ζ_x`, `w ↦ ∫ (w + φ⁰) ζ_x` are continuous on all of `W`.
