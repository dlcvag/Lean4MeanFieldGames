---
type: "theorem"
title: "The Itô integral of the time variable"
summary: "For a real Brownian motion B started at 0 and jointly measurable in (s, ω), ∫_0^t s dB_s = t B_t − ∫_0^t B_s ds almost surely (Øksendal, Example 4.1.4)."
tags: ["analysis", "stochastic", "ito-integral", "brownian-motion", "integration-by-parts", "oksendal"]
aliases: ["Oksendal Example 4.1.4", "Oksendal Exercise 3.1", "integral of s dB_s", "∫ s dB = tB - ∫ B ds"]
lean: ["AnalysisBase.Stochastic.itoIntegral_time"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIntegralTime"
task: "OKSENDAL-ITO-INTEGRAL-TIME"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]), started at $0$, such that $(s,\omega)\mapsto B_s(\omega)$ is measurable. Then for every $t\ge0$,
$$
\int_0^ts\,dB_s=tB_t-\int_0^tB_s\,ds\qquad\text{for almost all }\omega .
$$

The stochastic integrals are Itô integrals in the sense of [[Ito-Integral]]. The integrals in $ds$ over $[0,t]$ are taken with Lebesgue measure on $[0,t]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

It is the simplest integration by parts for the Itô integral (Øksendal's Theorem 4.1.5 with $f(s)=s$): the integral of a deterministic, smooth integrand is the boundary term minus a Lebesgue integral of the path, with no correction term, unlike $\int_0^tB_s\,dB_s=\tfrac12B_t^2-\tfrac12t$ ([[Ito-Integral-Brownian]]). The book derives it from the Itô formula; here it is proved from the definition of the integral, before the Itô formula is formalized, which is the book's Exercise 3.1: $\int_0^ts\,dB_s=tB_t-\int_0^tB_s\,ds$, from Definition 3.1.6 alone (printed p. 37), with the hint $\sum_j\Delta(s_jB_j)=\sum_js_j\Delta B_j+\sum_jB_{j+1}\Delta s_j$.

## Proof idea

On the uniform partitions $t_j=jt/N$ of $[0,t]$, the step processes $\varphi_N=\sum_jt_{j+1}\mathcal X_{[t_j,t_{j+1})}$, with deterministic coefficients, are elementary ([[Elementary-Processes]]) and tend to $s\mapsto s$ in $L^2(ds\otimes P)$, since $|\varphi_N(s)-s|\le t/N$ on $[0,t)$. So their integrals $\sum_jt_{j+1}(B_{t_{j+1}}-B_{t_j})$ tend to $\int_0^ts\,dB_s$ in $L^2(P)$ (Corollary 3.1.8, [[Ito-Isometry]]). Summation by parts, with $t_0=0$, gives $\sum_jt_{j+1}(B_{t_{j+1}}-B_{t_j})=tB_t-\sum_jB_{t_j}(t_{j+1}-t_j)=tB_t-\int_0^t\psi_N(s)\,ds$ for every $\omega$, where $\psi_N=\sum_jB_{t_j}\mathcal X_{[t_j,t_{j+1})}$ is the step approximation of $B$. By the Cauchy–Schwarz inequality, $E[(\int_0^t(\psi_N(s)-B_s)\,ds)^2]\le t\,E\int_0^t(\psi_N(s)-B_s)^2\,ds$, which tends to $0$ ([[Ito-Integral-Brownian]]). Two limits in $L^2(P)$ of the same sequence agree almost surely.

## Fidelity

Øksendal (6th edition), Example 4.1.4, printed pp. 45–46: Itô's formula for $g(t,x)=tx$ and $Y_t=tB_t$ gives $d(tB_t)=B_tdt+tdB_t$, that is, $tB_t=\int_0^tB_sds+\int_0^tsdB_s$, or $\int_0^tsdB_s=tB_t-\int_0^tB_sds$, as in an integration by parts. The Lean statement is `itoIntegral_time (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) : itoIntegral B ℱ P 0 t (fun s _ ↦ (s : ℝ)) =ᵐ[P] fun ω ↦ (t : ℝ) * B t ω - ∫ s, B s ω ∂(timeVolume 0 t)`. Differences, all deliberate:

- The book obtains the identity from the Itô formula (Theorem 4.1.2) with $g(t,x)=tx$. The Itô formula is formalized separately ([[Ito-Formula]]), and the proof here does not use it: it is direct, from the definition of the integral; the statement is the book's conclusion.
- Joint measurability of $(s,\omega)\mapsto B_s(\omega)$ is assumed (`hBm`), so that $\omega\mapsto\int_0^tB_s(\omega)\,ds$ is a random variable. Øksendal's $B$ is a version with continuous paths, which is jointly measurable; a pre-Brownian motion in Mathlib's sense need not be.
- $\int_0^tB_s\,ds$ is the Lebesgue integral of the path over $[0,t]$ (`timeVolume 0 t`). The path is integrable for almost every $\omega$, since $E\int_0^tB_s^2\,ds<\infty$; on the null set where it is not, the Bochner integral is `0`, which does not affect an almost sure equality.
- $B_0=0$ is part of the hypothesis that $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), the book's $P=P^0$.
- The integral is a class in $L^2(P)$ ([[Ito-Integral]]), so the equality holds almost surely, as the book's. The integrand $s\mapsto s$ is deterministic and bounded on $[0,t]$, so it lies in $\mathcal V(0,t)$.
- $t=0$ is included, where both sides are $0$ almost surely.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIntegralTime`

**Lean:** `AnalysisBase.Stochastic.itoIntegral_time`, in `AnalysisBase.Stochastic.ItoIntegralTime`

```lean
AnalysisBase.Stochastic.itoIntegral_time.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (t : NNReal) :
  ↑↑(AnalysisBase.Stochastic.itoIntegral B ℱ P 0 t fun s x => ↑s) =ᵐ[P] fun ω =>
    ↑t * B t ω - ∫ (s : NNReal), B s ω ∂AnalysisBase.Stochastic.timeVolume 0 t
```

**Proof record:** [[Ito-Integral-Time.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
- [[Ito-Integral]]
<!-- generated:end -->
