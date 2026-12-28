---
type: "theorem"
title: "The Itô isometry"
summary: "For a real Brownian motion B for a filtration and every f in V(S, T), E[(∫_S^T f dB)²] = E[∫_S^T f² dt]; and if f_n → f in L²(dt ⊗ P) within V(S, T), then ∫ f_n dB → ∫ f dB in L²(P) (Øksendal, Corollaries 3.1.7 and 3.1.8)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Corollary 3.1.7", "Oksendal Corollary 3.1.8", "Oksendal (3.1.14)", "Ito isometry"]
lean: ["AnalysisBase.Stochastic.integral_sq_itoIntegral", "AnalysisBase.Stochastic.tendsto_itoIntegral"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoDensity"
task: "OKSENDAL-ITO-ISOMETRY"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B$ be a real pre-Brownian motion for $(\mathcal F_t)$ under $P$ ([[Filtered-Brownian-Motion]]), and let $0\le S\le T$. Call a process $f:[0,\infty)\times\Omega\to\mathbb R$ an element of $\mathcal V(S,T)$ when $(t,\omega)\mapsto f(t,\omega)$ is measurable, $f$ is adapted, and $E\int_S^T f(t,\omega)^2\,dt<\infty$ ([[Ito-Class]]).

1. **The Itô isometry.** For every $f\in\mathcal V(S,T)$,
$$
E\Bigl[\Bigl(\int_S^T f(t,\omega)\,dB_t(\omega)\Bigr)^2\Bigr]=E\Bigl[\int_S^T f(t,\omega)^2\,dt\Bigr].
$$
2. **Continuity.** If $f_n,f\in\mathcal V(S,T)$ and $E\bigl[\int_S^T(f_n(t,\omega)-f(t,\omega))^2\,dt\bigr]\to0$, then $\int_S^T f_n\,dB\to\int_S^T f\,dB$ in $L^2(P)$.

The stochastic integrals are Itô integrals in the sense of [[Ito-Integral]].

## Why it matters

These are the basic estimates of the Itô integral ([[Ito-Integral]]). The isometry identifies the $L^2(P)$ norm of a stochastic integral with a deterministic-looking quantity, and the continuity lets one compute integrals as limits, as in Example 3.1.9 and Theorem 3.2.1.

## Proof idea

By the density of the elementary processes ([[Elementary-Processes-Dense]]), the class of $f$ lies in the closure of the elementary processes, on which the integral is an isometry ([[Ito-Integral-Extension]]). The isometry becomes item 1 once the $L^2$ norms are written as integrals, using Fubini on $[S,T]\times\Omega$. Item 2 is the continuity of a linear isometry.

## Fidelity

Øksendal (6th edition), printed p. 29: "Corollary 3.1.7 (The Itô isometry) $E\bigl[\bigl(\int_S^T f(t,\omega)\,dB_t\bigr)^2\bigr]=E\bigl[\int_S^T f^2(t,\omega)\,dt\bigr]$ for all $f\in\mathcal V(S,T)$." (3.1.14). "Corollary 3.1.8 If $f(t,\omega)\in\mathcal V(S,T)$ and $f_n(t,\omega)\in\mathcal V(S,T)$ for $n=1,2,\dots$ and $E\bigl[\int_S^T(f_n(t,\omega)-f(t,\omega))^2\,dt\bigr]\to0$ as $n\to\infty$, then $\int_S^T f_n(t,\omega)\,dB_t(\omega)\to\int_S^T f(t,\omega)\,dB_t(\omega)$ in $L^2(P)$ as $n\to\infty$."

Differences:

- **Membership in $\mathcal V(S,T)$** is written as the three conditions of Definition 3.1.4, as hypotheses on the process $f$. Square integrability on $[S,T]\times\Omega$ is condition (iii).
- **The Brownian motion** is a real pre-Brownian motion for a filtration that is a parameter, as in [[Elementary-Ito-Isometry]]. The book's $B$ is a Brownian motion started at $0$ with the filtration it generates, under $P=P^0$.
- **The integrals.** The right side of item 1 integrates first in $t$, against Lebesgue measure on $[S,T]$, and then in $\omega$, as the book writes it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoDensity`

**Lean:** `AnalysisBase.Stochastic.integral_sq_itoIntegral`, in `AnalysisBase.Stochastic.ItoDensity`

```lean
AnalysisBase.Stochastic.integral_sq_itoIntegral.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P) {S T : NNReal} {f : NNReal → Ω → ℝ}
  (hfm : Measurable (Function.uncurry f)) (hfa : MeasureTheory.Adapted ℱ f)
  (hf :
    MeasureTheory.MemLp (Function.uncurry f) 2 ((AnalysisBase.Stochastic.timeVolume S T).prod P)) :
  ∫ (ω : Ω), ↑↑(AnalysisBase.Stochastic.itoIntegral B ℱ P S T f) ω ^ 2 ∂P =
    ∫ (ω : Ω), ∫ (t : NNReal), f t ω ^ 2 ∂AnalysisBase.Stochastic.timeVolume S T ∂P
```

**Proof record:** [[Ito-Isometry.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
- [[Ito-Integral]]
<!-- generated:end -->
