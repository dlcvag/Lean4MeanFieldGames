---
type: "theorem"
title: "The fourth moment of the increments of Brownian motion"
summary: "For an n-dimensional pre-Brownian motion, E|B_t − B_s|⁴ = n(n+2)|t − s|², so with measurable values it satisfies Kolmogorov's condition with exponents 4 and 2 and constant n(n+2)."
tags: ["analysis", "stochastic", "brownian-motion", "kolmogorov", "oksendal"]
aliases: ["Oksendal (2.2.14)", "Oksendal Exercise 2.8", "Kolmogorov condition for Brownian motion"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_norm_sub_pow_four", "AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_pow_four", "AnalysisBase.Stochastic.IsPreBrownianMotion.isKolmogorovProcess"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionFourthMoment"
task: "OKSENDAL-BROWNIAN-MOTION-FOURTH-MOMENT"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space, $n\in\mathbb N$, $x\in\mathbb R^n$, and let $B$ be an $n$-dimensional pre-Brownian motion started at $x$ under $P$ ([[Brownian-Motion]]). For all times $s,t\ge0$ the function $\omega\mapsto|B_t(\omega)-B_s(\omega)|^4$ is integrable, and
$$
E\bigl[|B_t-B_s|^4\bigr]=n(n+2)\,|t-s|^2 .
$$
If moreover each $B_t$ is measurable, then $B$ satisfies Kolmogorov's condition with exponents $4$ and $2$ and constant $n(n+2)$: each pair $\omega\mapsto(B_s(\omega),B_t(\omega))$ is measurable for the Borel $\sigma$-algebra of $\mathbb R^n\times\mathbb R^n$, and
$$
\int|B_s-B_t|^4\,dP\le n(n+2)\,|s-t|^{2}\qquad\text{for all } s,t\ge0 .
$$

## Why it matters

This is the estimate Øksendal uses on p. 15 to apply Kolmogorov's continuity theorem (Theorem 2.2.3) with $\alpha=4$, $D=n(n+2)$, $\beta=1$, which gives Brownian motion a continuous version. The construction of [[Brownian-Motion-Existence]] uses the same fourth-moment estimate, in one dimension and at the dyadic times, with Markov's inequality. Mathlib states Kolmogorov's condition (`IsKolmogorovProcess`) but not the continuity theorem; this project proves the theorem in the book's form ([[Kolmogorov-Continuity-Theorem]]), and with it that Brownian motion has a continuous version ([[Brownian-Motion-Continuous-Version]]).

## Proof idea

The coordinates $Z_i=B^{(i)}_t-B^{(i)}_s$ of the increment are independent, each centred Gaussian with variance $v=|t-s|$, so $E[Z_i^2]=v$ and $E[Z_i^4]=3v^2$ (from $E[(G^2-1)^2]=2$ for a standard Gaussian $G$, the orthogonality of the Hermite polynomial $H_2=X^2-1$, and scaling). Expanding $|B_t-B_s|^4=\bigl(\sum_iZ_i^2\bigr)^2=\sum_iZ_i^4+\sum_{i\ne j}Z_i^2Z_j^2$ and using independence for the cross terms gives $3nv^2+n(n-1)v^2=n(n+2)v^2$, Øksendal's Exercise 2.8. The Kolmogorov condition is this identity written as a lower Lebesgue integral of the extended distance.

## Fidelity

Øksendal (6th edition), (2.2.14), printed p. 14, gives $E^x[|B_t-B_s|^4]=n(n+2)|t-s|^2$ and leaves the proof to Exercise 2.8. On p. 15 it is used as Kolmogorov's condition (2.2.13), with $\alpha=4$, $D=n(n+2)$ and $\beta=1$. Differences, all deliberate:

- The identity is stated for a pre-Brownian motion, with no continuity of paths, since it concerns the laws only; Øksendal's $E^x$ is the expectation under $P$ for the process started at $x$, which [[Brownian-Motion]] writes as a parameter.
- (2.2.13) asks the bound for $0\le s,t\le T$ for each $T$, with constants that may depend on $T$; here it holds for all $s,t\ge0$ with one constant, in Mathlib's form: the exponent of $|s-t|$ is $q=1+\beta=2$, and the integral is the lower Lebesgue integral of the extended distance raised to $p=\alpha=4$.
- Mathlib's condition also asks each pair $(B_s,B_t)$ to be measurable, which the measurability of each $B_t$, the book's convention for random variables, gives.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionFourthMoment`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_norm_sub_pow_four`, in `AnalysisBase.Stochastic.BrownianMotionFourthMoment`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_norm_sub_pow_four.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P) (s t : NNReal) :
  MeasureTheory.Integrable (fun ω => ‖B t ω - B s ω‖ ^ 4) P
```

**Proof record:** [[Brownian-Motion-Fourth-Moment.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->
