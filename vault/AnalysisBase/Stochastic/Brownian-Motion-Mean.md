---
type: "theorem"
title: "Mean of Brownian motion"
summary: "An n-dimensional pre-Brownian motion started at x has finite moments of every finite order, and its mean at every time t is x."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.8)", "E^x[B_t] = x"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.memLp_eval", "AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_eval", "AnalysisBase.Stochastic.IsPreBrownianMotion.integral_eval"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionMoments"
task: "OKSENDAL-BROWNIAN-MOTION-MEAN"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional pre-Brownian motion started at $x\in\mathbb R^n$ under a measure $P$ ([[Brownian-Motion]]) and let $t\ge 0$. Then $B_t$ lies in $L^p(P;\mathbb R^n)$ for every finite $p$, in particular it is integrable, and
$$
\int_\Omega B_t\,dP = x .
$$

## Why it matters

It is Øksendal's (2.2.8), the first of the basic properties of Brownian motion: the process is centred at its starting point. The integrability statements are the hypotheses that the covariance computations of (2.2.9) and (2.2.12) need.

## Proof idea

For each coordinate $i$, $B^{(i)}_t-x_i$ has the centred Gaussian law of variance $t$ (Mathlib's `IsPreBrownianReal.hasLaw_eval`), so it has finite moments of every finite order and mean $0$. Adding the constant $x_i$ gives the same for $B^{(i)}_t$, with mean $x_i$. A vector in $\mathbb R^n$ is in $L^p$ exactly when its coordinates are, and the integral of a vector is computed coordinatewise.

## Fidelity

Øksendal (6th edition), (2.2.8), printed p. 13: $E^x[B_t]=x$ for all $t\ge 0$, with $E^x$ the expectation for the process started at $x$, as [[Brownian-Motion]] explains. The statement here is the same, with $E^x$ written as the integral against $P$. The two integrability statements, which the book does not state, are included so that the identity is not vacuous: a Bochner integral of a non-integrable function is $0$ in Lean. Only the laws are used, so the result is stated for a pre-Brownian motion, which covers a Brownian motion.

The exponent $p=\infty$ is excluded because the statement fails there. For $n=1$, $x=0$ and $t=1$, $B_1$ has the law $N(0,1)$, and for every $M\ge0$
$$P(|B_1|>M)=2\int_M^\infty(2\pi)^{-1/2}e^{-z^2/2}\,dz>0,$$
so $B_1$ is in $L^p(P)$ for every finite $p$ and is not in $L^\infty(P)$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionMoments`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.memLp_eval`, in `AnalysisBase.Stochastic.BrownianMotionMoments`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.memLp_eval.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P)
  (t : NNReal) {p : ENNReal} (hp : p ≠ ⊤) : MeasureTheory.MemLp (B t) p P
```

**Proof record:** [[Brownian-Motion-Mean.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->
