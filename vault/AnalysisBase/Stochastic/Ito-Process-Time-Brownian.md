---
type: "theorem"
title: "d(t B_t) = B_t dt + t dB_t"
summary: "For a real Brownian motion B for a filtration, jointly measurable in (t, ω), t B_t is the Itô process with u = B and v = t (Øksendal, Example 4.1.4)."
tags: ["analysis", "stochastic", "ito-process", "brownian-motion", "oksendal"]
aliases: ["Oksendal Example 4.1.4 (Ito process form)", "Ito process t B_t"]
lean: ["AnalysisBase.Stochastic.isItoProcess_time_mul_brownian"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoProcessTime"
task: "OKSENDAL-ITO-PROCESS-TIME-BROWNIAN"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable. Then $tB_t$ is the Itô process ([[Ito-Process]])
$$d(tB_t)=B_t\,dt+t\,dB_t,$$
that is, $tB_t=0\cdot B_0+\int_0^tB_s\,ds+\int_0^ts\,dB_s$ almost surely for each $t$, with $u=B$ and $v(s,\omega)=s$.

## Why it matters

It is Øksendal's first application of the Itô formula (Theorem 4.1.2), with $g(t,x)=tx$, and it reads as an integration by parts. Here it is proved without the Itô formula ([[Ito-Formula]]), from the identity of [[Ito-Integral-Time]].

## Proof idea

The time $v(s,\omega)=s$ is bounded on $[0,T]$, so it lies in $\mathcal V(0,T)\subseteq\mathcal W(0,T)$ ([[Ito-Integral-W-Properties]]). The drift $u=B$ is jointly measurable and adapted, and $E\int_0^n|B_s|\,ds<\infty$ by Fubini, so almost surely $\int_0^n|B_s|\,ds<\infty$ for every integer $n$, hence $\int_0^t|B_s|\,ds<\infty$ for every $t$: this is (4.1.5). On $\mathcal V(0,t)$ the integral (3.3.1) agrees almost surely with that of Definition 3.1.6 ([[Ito-Integral-W-Properties]]), which is $tB_t-\int_0^tB_s\,ds$ by [[Ito-Integral-Time]]; this gives (4.1.3).

## Fidelity

Øksendal (6th edition), Example 4.1.4, printed pp. 45–46: "Then by Itô's formula, $dY_t=B_tdt+tdB_t+0$ i.e. $d(tB_t)=B_tdt+tdB_t$ or $tB_t=\int_0^tB_sds+\int_0^tsdB_s$ or $\int_0^tsdB_s=tB_t-\int_0^tB_sds$". The last form is [[Ito-Integral-Time]]; this note is the differential form. Differences, all deliberate:

- $B$ is a pre-Brownian motion for the filtration, with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable, as in [[Ito-Integral-Time]]: the book's $B$ is a version with continuous paths, which is jointly measurable.
- The Itô process is in the sense of [[Ito-Process]], whose differences from Definition 4.1.1 that note lists; in particular (4.1.3) holds almost surely for each $t$.
- The proof does not use the Itô formula, as noted above.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoProcessTime`

**Lean:** `AnalysisBase.Stochastic.isItoProcess_time_mul_brownian`, in `AnalysisBase.Stochastic.ItoProcessTime`

```lean
AnalysisBase.Stochastic.isItoProcess_time_mul_brownian.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBm : Measurable (Function.uncurry B)) :
  AnalysisBase.Stochastic.IsItoProcess (fun t ω => ↑t * B t ω) B (fun s x => ↑s) B ℱ P
```

**Proof record:** [[Ito-Process-Time-Brownian.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Process]]
<!-- generated:end -->
