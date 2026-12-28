---
type: "theorem"
title: "Brownian motion starts at its starting point"
summary: "The measure of an n-dimensional pre-Brownian motion started at x is a probability measure, and B_0 = x almost surely."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["P^x(B_0 = x) = 1"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure", "AnalysisBase.Stochastic.IsPreBrownianMotion.ae_eq_start"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotion"
task: "OKSENDAL-BROWNIAN-MOTION-START"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional pre-Brownian motion started at $x\in\mathbb R^n$ under a measure $P$ on $\Omega$ ([[Brownian-Motion]]). Then

1. $P$ is a probability measure, $P(\Omega)=1$; and
2. $B_0(\omega)=x$ for $P$-almost every $\omega$, that is $P(B_0=x)=1$.

Both hold for an $n$-dimensional Brownian motion, which is in particular a pre-Brownian motion.

## Why it matters

It is the observation $P^x(B_0=x)=1$ in Øksendal's Definition 2.2.1, and it shows that the starting point of the definition is the actual starting point of the paths. The first part lets later results use expectations and laws under $P$ without assuming separately that $P$ is a probability measure.

## Proof idea

1. Independence of the coordinate processes, as Mathlib defines it, includes the empty family of events, which gives $P(\Omega)=1$ (Mathlib's `iIndep.isProbabilityMeasure`). This holds even for $n=0$.
2. For each coordinate, $B_0^{(i)}-x_i$ has the law of the real Brownian motion at time $0$, the Dirac mass at $0$, so it vanishes almost surely (Mathlib's `IsPreBrownianReal.eval_zero_ae_eq_zero`). There are finitely many coordinates, so almost surely all vanish at once, and then $B_0=x$.

## Fidelity

Øksendal (6th edition), Definition 2.2.1, printed p. 12, states $P^x(B_0=x)=1$ in parentheses, with no proof: it follows from (2.2.1) with the convention $p(0,x,y)\,dy=\delta_x(y)$. Here it follows from the coordinate form of the definition, as [[Brownian-Motion]] explains. Part 1 is not in the book, where $P^x$ is a probability measure by construction; it is recorded because the definition here does not assume it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotion`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure`, in `AnalysisBase.Stochastic.BrownianMotion`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P) : MeasureTheory.IsProbabilityMeasure P
```

**Proof record:** [[Brownian-Motion-Start.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->
