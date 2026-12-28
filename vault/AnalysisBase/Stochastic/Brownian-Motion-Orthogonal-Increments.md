---
type: "theorem"
title: "Orthogonality of Brownian increments"
summary: "For r <= s <= u <= v, the increments B_s - B_r and B_v - B_u of an n-dimensional pre-Brownian motion are orthogonal in L^2: E<B_s - B_r, B_v - B_u> = 0."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.12)", "E^x[(B_{t_i} - B_{t_{i-1}})(B_{t_j} - B_{t_{j-1}})] = 0"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_sub_eq_zero"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionMoments"
task: "OKSENDAL-BROWNIAN-MOTION-ORTHOGONAL-INCREMENTS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be an $n$-dimensional pre-Brownian motion started at $x$ under a measure $P$ ([[Brownian-Motion]]) and let $0\le r\le s\le u\le v$. Then
$$
\int_\Omega \langle B_s-B_r,\,B_v-B_u\rangle\,dP = 0 .
$$

## Why it matters

It is Øksendal's (2.2.12), the uncorrelatedness of increments over disjoint time intervals, from which he deduces that the increments are independent (2.2.11).

## Proof idea

Write $B_s-B_r=(B_s-x)-(B_r-x)$ and expand the inner product into four terms of the form $\langle B_a-x,B_b-x\rangle$. By [[Brownian-Motion-Covariance]] their expectations are $n\min(a,b)$, and the combination $\min(s,v)-\min(s,u)-\min(r,v)+\min(r,u)=s-s-r+r$ vanishes when $r\le s\le u\le v$.

## Fidelity

Øksendal (6th edition), (2.2.12), printed p. 14: $E^x[(B_{t_i}-B_{t_{i-1}})(B_{t_j}-B_{t_{j-1}})]=0$ when $t_i<t_j$, the product being the dot product. The statement here is more general: it is for any $r\le s\le u\le v$, which contains the book's case $t_{i-1}<t_i\le t_{j-1}<t_j$, with $E^x$ written as the integral against $P$ and the dot product as the inner product. Integrability of the integrand follows from [[Brownian-Motion-Covariance]]; the integral of a non-integrable function would be $0$ in Lean, but here the integrand is integrable, so the identity is not vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionMoments`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_sub_eq_zero`, in `AnalysisBase.Stochastic.BrownianMotionMoments`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_sub_eq_zero.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P) {r s u v : NNReal} (hrs : r ≤ s)
  (hsu : s ≤ u) (huv : u ≤ v) : ∫ (ω : Ω), inner ℝ (B s ω - B r ω) (B v ω - B u ω) ∂P = 0
```

**Proof record:** [[Brownian-Motion-Orthogonal-Increments.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->
