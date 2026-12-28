# Proposal: ABGU-EXISTENCE-MAIN

## `RankingMFPChallenge.Theorems.existence_weak`

Statement: under Assumptions 1 to 4, the associated problem has a weak solution in the sense of
Definition 1.4 (Theorem 1.6, `Existence theorem`, l. 400).

```lean
theorem Theorems.existence_weak (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hgrowth : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H) :
    ∃ φ : SpaceTime → ℝ, IsWeakSolution T H m₀ mT φ
```

## Helper results (prefix `main_`, namespace `RankingMFPChallenge.Existence`)

* `main_bv_traces`: the limit of Corollary 3.20 is an `IsBVRect` with some integrable traces.
* `main_isBVRect_add`: `ψ + φ⁰` is an `IsBVRect` with `μ_t = D_tψ + φ⁰_t dz`,
  `μ_x = D_xψ + φ⁰_x dz`, traces `φ⁰(0,·)`, `φ⁰(T,·)`, `φL`, `φR + 1`, if the temporal traces of
  `ψ` vanish.
* `main_weak_inequality`: Proposition 3.22 for `η̃ = η - φ⁰` is the inequality of Definition 1.4.
* `main_integralSigned_add`, `main_density`, `main_density_cont`, `main_integrable_jordan`,
  `main_integralSigned_congr`: pairing of a signed measure with a function (sums, densities,
  measures carried by `Ω`).
* New definition: `mainRho T g`, the signed measure `g dz` on `Ω`.

`MainTheorems.lean` restates nothing: it imports the modules of the six targets.
