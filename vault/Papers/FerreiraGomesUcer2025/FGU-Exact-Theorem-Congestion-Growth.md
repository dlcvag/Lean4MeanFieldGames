---
type: "theorem"
title: "Strong solutions under congestion growth, in the exact form"
summary: "Strong solutions exist for every Lebesgue measurable monotone Hamiltonian with congestion growth."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.exists_strongSolution_of_congestionGrowth"]
challenge: "Challenges.Papers.FerreiraGomesUcer2025.Exact"
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$, and let $Q$ be the [[FGU-Exact-Torus|unit cube]] in $\mathbb{R}^d$. Let $H$ and $D_pH$ form a [[FGU-Exact-Monotone-Hamiltonian|monotone Hamiltonian]] with [[FGU-Exact-Growth|congestion growth]], with constants $C,\alpha,\beta,\tau$, and let $V \in L^{(\beta+1)/\beta}(Q)$.

Then there are $m$, $u$ and $Du$ such that $(m,u,Du)$ is a [[FGU-Exact-Solutions|strong solution]] for $V$, $H$ and $D_pH$, with $m \in L^{\beta+1}(Q)$ and $Du$ a [[FGU-Exact-Sobolev-Gradient|Sobolev gradient]] of $u$ with exponent $\alpha(\beta+1)/\beta$.

## Why it matters

It is the paper's second main theorem, as the paper states it. It covers Hamiltonians that are singular at zero density.

## Proof idea

The statement is reduced to [[FGU-Theorem-Congestion-Growth]], whose proof follows the paper. By [[Caratheodory-Measurable-Version]], a Hamiltonian that is Lebesgue measurable in $x$ and continuous in $(p,m)$ agrees with a Borel one for almost every $x$, at every $(p,m)$. Reading it through the fractional part of $x$ makes it periodic, and the same is done for $V$. The Euclidean bounds give those for the maximum norm, with a larger constant and the same exponents. Every condition on a solution holds almost everywhere in $x$, so a solution for the new data is one for $V$ and $H$.

That theorem needs $d \ge 1$. For $d = 0$ the torus is one point, and the solution is $m = 1$ and $u = V - H(\cdot,0,1)$.

## Fidelity

This is `thm:main-congestion.growth`, in the paper's form. The differences recorded for [[FGU-Theorem-Congestion-Growth]] are removed:

- **Measurability.** $H$ is Lebesgue measurable.
- **Norms.** They are Euclidean.
- **The potential.** $V$ is any function in $L^{(\beta+1)/\beta}$ of the cube, that is, of the torus. No periodicity is asked.
- **Solutions.** The definition of a solution includes the spaces $L^1$ and $W^{1,1}$, as the paper's does.

- **Dimension.** Every $d \in \mathbb{N}$ is covered, $0$ included, so nothing depends on whether the paper's $\mathbb{N}$ starts at $0$ or $1$.

What remains:

- **The torus** is represented by the cube $[0,1)^d$, up to null sets. See [[FGU-Exact-Torus]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.Exact`

**Lean:** `StationaryMFGExact.exists_strongSolution_of_congestionGrowth`, in `Papers.FerreiraGomesUcer2025.Exact.Main`

```lean
StationaryMFGExact.exists_strongSolution_of_congestionGrowth {d : ℕ} {C α β τ : ℝ}
  (V : StationaryMFGExact.Field d)
  (H : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → ℝ)
  (DpH : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → StationaryMFGExact.Point d)
  (hmon : StationaryMFGExact.HypothesisMonotone H DpH)
  (hgrowth : StationaryMFGExact.CongestionGrowth C α β τ H DpH)
  (hV : MeasureTheory.MemLp V (ENNReal.ofReal ((β + 1) / β)) (StationaryMFGExact.cubeMeasure d)) :
  ∃ m u Du,
    StationaryMFGExact.IsStrongSolution V H DpH m u Du ∧
      MeasureTheory.MemLp m (ENNReal.ofReal (β + 1)) (StationaryMFGExact.cubeMeasure d) ∧
        StationaryMFGExact.HasSobolevGradient (ENNReal.ofReal (α * (β + 1) / β)) u Du
```

**Proof record:** [[FGU-Exact-Theorem-Congestion-Growth.proof]]

## Lean dependencies

- [[FGU-Exact-Growth]]
- [[FGU-Exact-Monotone-Hamiltonian]]
- [[FGU-Exact-Sobolev-Gradient]]
- [[FGU-Exact-Solutions]]
- [[FGU-Exact-Torus]]
<!-- generated:end -->
