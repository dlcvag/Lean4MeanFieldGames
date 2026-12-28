---
type: "theorem"
title: "d(½B_t²) = ½ dt + B_t dB_t"
summary: "For a real Brownian motion B for a filtration, started at 0 and jointly measurable, ½B_t² is the Itô process with u = ½ and v = B (Øksendal, Section 4.1, the example after Definition 4.1.1)."
tags: ["analysis", "stochastic", "ito-process", "oksendal"]
aliases: ["Oksendal (4.1.2)", "Ito process of half B squared"]
lean: ["AnalysisBase.Stochastic.isItoProcess_brownian_sq"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoProcess"
task: "OKSENDAL-ITO-PROCESS-BROWNIAN-SQUARE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), started at $0$, with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable. Then $\tfrac12B_t^2$ is the Itô process ([[Ito-Process]])
$$d\big(\tfrac12B_t^2\big)=\tfrac12\,dt+B_t\,dB_t,$$
that is, $\tfrac12B_t^2=\tfrac12B_0^2+\int_0^t\tfrac12\,ds+\int_0^tB_s\,dB_s$ almost surely for each $t$, with $u=\tfrac12$ and $v=B$.

## Why it matters

It is the book's first example of an Itô process, and the simplest instance of the Itô formula (Theorem 4.1.2) with $g(t,x)=\tfrac12x^2$: the image of an Itô integral under a smooth map has a $dt$ term.

## Proof idea

$B$ is square integrable on $[0,T]\times\Omega$, so $B\in\mathcal V(0,T)\subseteq\mathcal W(0,T)$ for every $T$ ([[Ito-Integral-W-Properties]]). The drift $\tfrac12$ is constant. On $\mathcal V(0,t)$ the integral (3.3.1) agrees almost surely with that of Definition 3.1.6 ([[Ito-Integral-W-Properties]]), which is $\tfrac12B_t^2-\tfrac12t$ by Example 3.1.9 ([[Ito-Integral-Brownian]]); with $B_0=0$ almost surely and $\int_0^t\tfrac12\,ds=\tfrac12t$ this is (4.1.3).

## Fidelity

Øksendal (6th edition), Section 4.1, printed pp. 43–44: from Example 3.1.9, (4.1.1) $\int_0^tB_sdB_s=\frac12B_t^2-\frac12t$, or (4.1.2) $\frac12B_t^2=\int_0^t\frac12ds+\int_0^tB_sdB_s$, and after Definition 4.1.1: "For example, (4.1.1) (or (4.1.2)) may be represented by $d(\frac12B_t^2)=\frac12dt+B_tdB_t$." Differences, all deliberate:

- $B$ is a pre-Brownian motion for the filtration, with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable, as in [[Ito-Integral-Brownian]]: the book's $B$ is a version with continuous paths (its convention after Theorem 2.2.3), which is jointly measurable.
- The Itô process is in the sense of [[Ito-Process]], whose differences from Definition 4.1.1 that note lists; in particular (4.1.3) holds almost surely for each $t$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoProcess`

**Lean:** `AnalysisBase.Stochastic.isItoProcess_brownian_sq`, in `AnalysisBase.Stochastic.ItoProcess`

```lean
AnalysisBase.Stochastic.isItoProcess_brownian_sq.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBm : Measurable (Function.uncurry B)) :
  AnalysisBase.Stochastic.IsItoProcess (fun t ω => B t ω ^ 2 / 2) (fun x x_1 => 1 / 2) B B ℱ P
```

**Proof record:** [[Ito-Process-Brownian-Square.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Process]]
<!-- generated:end -->
