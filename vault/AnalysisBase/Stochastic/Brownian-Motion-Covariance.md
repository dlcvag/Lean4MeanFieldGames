---
type: "theorem"
title: "Covariance of Brownian motion"
summary: "For an n-dimensional pre-Brownian motion started at x, E<B_t - x, B_s - x> = n min(s, t), and in particular E|B_t - x|^2 = n t."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.9)", "E^x[(B_t - x)(B_s - x)] = n min(s,t)"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_inner_sub_start", "AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_start", "AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_start_sq"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionMoments"
task: "OKSENDAL-BROWNIAN-MOTION-COVARIANCE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional pre-Brownian motion started at $x\in\mathbb R^n$ under a measure $P$ ([[Brownian-Motion]]) and let $s,t\ge 0$. Then $\langle B_t-x,B_s-x\rangle$ is integrable,
$$
\int_\Omega \langle B_t-x,\,B_s-x\rangle\,dP = n\min(s,t),
\qquad
\int_\Omega |B_t-x|^2\,dP = n\,t .
$$

## Why it matters

It is Øksendal's (2.2.9): the covariance of Brownian motion, from which the mean square increment (2.2.10) and the orthogonality of increments (2.2.12) follow.

## Proof idea

The inner product is the sum over coordinates of products $(B^{(i)}_t-x_i)(B^{(i)}_s-x_i)$. Each coordinate of $B-x$ is a real pre-Brownian motion, so it is centred and square integrable, and its covariance is $\min(s,t)$ (Mathlib's `IsPreBrownianReal.covariance_eval`); being centred, the covariance is the expectation of the product. Summing the $n$ coordinates gives $n\min(s,t)$. The second identity is the case $s=t$, since $\langle v,v\rangle=|v|^2$.

## Fidelity

Øksendal (6th edition), (2.2.9), printed p. 13: $E^x[(B_t-x)^2]=nt$ and $E^x[(B_t-x)(B_s-x)]=n\min(s,t)$, where the product of two vectors means the dot product and the square of a vector its squared Euclidean norm. The statement here is the same, with $(B_t-x)(B_s-x)$ written as the inner product $\langle B_t-x,B_s-x\rangle$ and $E^x$ as the integral against $P$. The integrability statement, which the book does not state, is included so that the integral identities are not vacuous: a Bochner integral of a non-integrable function is $0$ in Lean. The result is stated for a pre-Brownian motion, which covers a Brownian motion.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionMoments`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_inner_sub_start`, in `AnalysisBase.Stochastic.BrownianMotionMoments`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_inner_sub_start.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P) (s t : NNReal) :
  MeasureTheory.Integrable (fun ω => inner ℝ (B t ω - x) (B s ω - x)) P
```

**Proof record:** [[Brownian-Motion-Covariance.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->
