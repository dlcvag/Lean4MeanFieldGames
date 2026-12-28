---
type: "theorem"
title: "Bounds and limit of the discrete spectral gap on the periodic grid"
summary: "The discrete spectral gap 4N^2 sin^2(pi/N) is at least 16 and less than 4 pi^2 for N at least 2, and tends to 4 pi^2."
tags: ["numerics", "finite-differences", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.periodicGridGap_bounds", "NumericsBase.Schemes.tendsto_periodicGridGap"]
challenge: "Challenges.NumericsBase.Schemes.PeriodicGridPoincare"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

For the discrete spectral gap $\lambda_{1,N}=4N^2\sin^2(\pi/N)$ of [[Periodic-Grid-Difference-Operators]]:

1. for every integer $N\ge2$, $16\le\lambda_{1,N}<4\pi^2$;
2. $\lambda_{1,N}\to4\pi^2$ as $N\to\infty$.

## Why it matters

The lower bound $16$ is the uniform constant in the discrete Poincaré inequality [[Periodic-Grid-Discrete-Poincare]]; the upper bound says that the discrete constant never exceeds the sharp continuous constant $4\pi^2$ of [[Periodic-C1-Wirtinger-Unit-Period]], and the limit says that it is the limit.

## Proof idea

By concavity of the sine on $[0,\pi/2]$, $\sin x\ge2x/\pi$ there, and $\pi/N\le\pi/2$, so $\sin(\pi/N)\ge2/N$ and $\lambda_{1,N}\ge4N^2(2/N)^2=16$. From $\sin x<x$ for $x>0$, $\lambda_{1,N}<4N^2(\pi/N)^2=4\pi^2$. The limit is that of $\sin x/x$ as $x\to0$, with $x=\pi/N$, since $\lambda_{1,N}=4\pi^2(\sin x/x)^2$.

## Fidelity

No printed source states this; it is an elementary estimate and a project lemma. The statements are as displayed: (1) assumes $2\le N$, and the limit is along the natural numbers, in the real numbers. For $N=1$ one has $\sin\pi=0$ and $\lambda_{1,1}=0$, which is why (1) assumes $N\ge2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.PeriodicGridPoincare`

**Lean:** `NumericsBase.Schemes.periodicGridGap_bounds`, in `NumericsBase.Schemes.PeriodicGridPoincare`

```lean
NumericsBase.Schemes.periodicGridGap_bounds {N : ℕ} (hN : 2 ≤ N) :
  16 ≤ NumericsBase.Schemes.periodicGridGap N ∧
    NumericsBase.Schemes.periodicGridGap N < 4 * Real.pi ^ 2
```

**Proof record:** [[Periodic-Grid-Spectral-Gap.proof]]

## Lean dependencies

- [[Periodic-Grid-Difference-Operators]]
<!-- generated:end -->
