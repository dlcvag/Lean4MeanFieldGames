---
type: "theorem"
title: "Mean square increment of Brownian motion"
summary: "For an n-dimensional pre-Brownian motion and s ≤ t, the expected squared Euclidean norm of B_t − B_s is n(t − s)."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.10)", "E|B_t - B_s|^2 = n(t - s)"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_sq"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotion"
task: "OKSENDAL-BROWNIAN-MOTION-INCREMENT-SECOND-MOMENT"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional pre-Brownian motion started at $x\in\mathbb R^n$ under a measure $P$ ([[Brownian-Motion]]), and let $0\le s\le t$. Then
$$
\int_\Omega |B_t-B_s|^2\,dP = n\,(t-s),
$$
where $|\cdot|$ is the Euclidean norm of $\mathbb R^n$.

## Why it matters

It is Øksendal's (2.2.10), the second-moment identity behind the Itô isometry of Chapter 3 and, through the fourth moment (2.2.14), behind Kolmogorov's continuity criterion for Brownian paths.

## Proof idea

The squared Euclidean norm is the sum of the squares of the coordinates. For each coordinate $i$, the increment $B_t^{(i)}-B_s^{(i)}$ is the increment of the real pre-Brownian motion $B^{(i)}-x_i$, so its law is the centred Gaussian law of variance $|t-s|=t-s$ (Mathlib's `IsPreBrownianReal.hasLaw_sub`). Its mean is $0$, so its second moment is its variance, $t-s$. Gaussian laws have finite second moments, so the integral of the sum is the sum of the integrals, $n(t-s)$.

## Fidelity

Øksendal (6th edition), (2.2.10), printed p. 13: $E^x[(B_t-B_s)^2]=n(t-s)$ if $t\ge s$, where the square of a vector means its squared Euclidean norm. The statement here is the same, with $E^x$ the integral against $P$ for the process started at $x$, as [[Brownian-Motion]] explains. Only the laws are used, so it is stated for a pre-Brownian motion, which covers a Brownian motion.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotion`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_sq`, in `AnalysisBase.Stochastic.BrownianMotion`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_sq.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P) {s t : NNReal} (hst : s ≤ t) :
  ∫ (ω : Ω), ‖B t ω - B s ω‖ ^ 2 ∂P = ↑n * (↑t - ↑s)
```

**Proof record:** [[Brownian-Motion-Increment-Second-Moment.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->
