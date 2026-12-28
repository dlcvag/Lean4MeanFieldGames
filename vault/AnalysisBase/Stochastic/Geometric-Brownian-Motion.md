---
type: "theorem"
title: "Geometric Brownian motion solves the population growth equation"
summary: "For a real Brownian motion B and an F_0-measurable N_0, N_t = N_0 exp((r - α²/2)t + αB_t) solves dN_t = rN_t dt + αN_t dB_t; E[N_t] = E[N_0]e^{rt} when N_0 is integrable and independent of B_t; and every solution with E[N_0²] < ∞ is this one (Øksendal, Example 5.1.1)."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "oksendal"]
aliases: ["Oksendal Example 5.1.1", "Oksendal (5.1.5)", "population growth model", "geometric Brownian motion"]
lean: ["AnalysisBase.Stochastic.isContinuousItoProcess_geometricBrownian", "AnalysisBase.Stochastic.integral_geometricBrownian", "AnalysisBase.Stochastic.ae_eq_geometricBrownian_of_isSDESolution"]
challenge: "Challenges.AnalysisBase.Stochastic.GeometricBrownianMotion"
task: "OKSENDAL-GEOMETRIC-BROWNIAN-MOTION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be a real Brownian motion for a filtration $(\mathcal F_t)$ ([[Filtered-Brownian-Motion]]), with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable and almost every path continuous, and let $r,\alpha\in\mathbb R$.

1. **(5.1.5) solves (5.1.3).** If $N_0$ is $\mathcal F_0$-measurable, then
$$N_t=N_0\exp\big((r-\tfrac12\alpha^2)t+\alpha B_t\big)\qquad(5.1.5)$$
is the continuous Itô process ([[Continuous-Ito-Process]])
$$dN_t=rN_t\,dt+\alpha N_t\,dB_t.\qquad(5.1.3)$$
2. **The mean** (the Remark after (5.1.6)). If $B$ is a real pre-Brownian motion, $N_0$ is integrable and independent of $B_t$, and $N_t$ is given by (5.1.5), then $E[N_t]=E[N_0]e^{rt}$.
3. **Uniqueness.** Let $B$ be a one-dimensional Brownian motion for $(\mathcal F_t)$ ([[Filtered-Brownian-Motion-Multidim]], with $m=1$), jointly measurable with almost every path continuous, and let $Z$ be $\mathcal F_0$-measurable with $E|Z|^2<\infty$. If $X$ solves $dX_t=rX_t\,dt+\alpha X_t\,dB_t$, $0\le t\le T$, $X_0=Z$, in the sense of [[SDE-Solution]] (with $n=m=1$), then almost surely $X_t=Z\exp\big((r-\frac12\alpha^2)t+\alpha B_t\big)$ for all $t\in[0,T]$.

## Why it matters

It is the book's first example of solving a stochastic differential equation with Itô's formula, and geometric Brownian motion is the standard model of a stochastic price (Chapters 10–12 of the book). The comparison with the Stratonovich solution $N_0\exp(rt+\alpha B_t)$ shows that the two interpretations of white noise give solutions with different behaviour.

## Proof idea

1. $B$ itself is the continuous Itô process $dB_t=0\,dt+1\,dB_t$, since $\int_0^t1\,dB=B_t$ almost surely ([[Ito-Integration-By-Parts]]) and $B_0=0$. Itô's formula ([[Ito-Formula]], in the form of [[Continuous-Ito-Process]]) with $g(t,x)=\exp((r-\frac12\alpha^2)t+\alpha x)$, for which $\partial_tg=(r-\frac12\alpha^2)g$, $\partial_xg=\alpha g$ and $\partial_{xx}g=\alpha^2g$, makes $G_t=g(t,B_t)$ the continuous Itô process $dG_t=rG_t\,dt+\alpha G_t\,dB_t$. An $\mathcal F_0$-measurable factor comes out of the Itô integral on $\mathcal W$, so $N=N_0G$ is the continuous Itô process with drift $rN$ and diffusion $\alpha N$.
2. By independence, $E[N_t]=E[N_0]\,e^{(r-\frac12\alpha^2)t}\,E[e^{\alpha B_t}]$, and $E[e^{\alpha B_t}]=e^{\frac12\alpha^2t}$ is the moment generating function of the Gaussian law $N(0,t)$ of $B_t$. The book computes $E[e^{\alpha B_t}]$ instead from Itô's formula for $Y_t=e^{\alpha B_t}$ and the differential equation $\frac d{dt}E[Y_t]=\frac12\alpha^2E[Y_t]$.
3. The coefficients $b(t,x)=rx$ and $\sigma(t,x)=\alpha x$ satisfy (5.2.1) and (5.2.2). By 1, (5.1.5) with $N_0=Z$ is a solution in the sense of [[SDE-Solution]]: its paths are continuous, and $E\int_0^T|N_t|^2dt<\infty$ since $Z$ is independent of $B_t$ and $E[e^{2\alpha B_t}]=e^{2\alpha^2t}$. Uniqueness in Theorem 5.2.1 ([[SDE-Existence-Uniqueness]]) then gives $X=N$.

## Fidelity

Øksendal (6th edition), Example 5.1.1, printed pp. 66–67: the population model of Chapter 1 is $\frac{dN_t}{dt}=a_tN_t$ with $N_0$ given and $a_t=r_t+\alpha W_t$, where $W_t$ is white noise and $\alpha$ is constant. For a constant $r_t=r$, the Itô interpretation (5.1.2) with $\sigma(t,x)=\alpha x$ is $dN_t=rN_tdt+\alpha N_tdB_t$ (5.1.3). The book then applies Itô's formula to $g(t,x)=\ln x$, $x>0$, and concludes "$N_t=N_0\exp((r-\frac12\alpha^2)t+\alpha B_t)$ (5.1.5)". The Remark: if $B_t$ is independent of $N_0$, then $E[N_t]=E[N_0]e^{rt}$, the value without noise. Differences, all deliberate and to be confirmed by the owner:

- The book derives (5.1.5) from (5.1.3) through $\ln N_t$, which needs $N_t>0$, and doesn't say in what sense the solution is unique. Statement 1 is the converse, that (5.1.5) solves (5.1.3), which needs no positivity, and statement 3 is the book's direction for solutions in the sense of Theorem 5.2.1, which asks $E|Z|^2<\infty$.
- $N_0$ is any $\mathcal F_0$-measurable random variable in statement 1, and in statement 3 it is $Z$, $\mathcal F_0$-measurable with $E|Z|^2<\infty$, the hypotheses of the existence part of [[SDE-Existence-Uniqueness]]. The book says only "$N_0$ given".
- $B$ is jointly measurable with almost every path continuous in statements 1 and 3, the book's convention from p. 15 on, as in [[Ito-Formula]]. Statement 2 needs only the law of $B_t$, so it asks $B$ to be a pre-Brownian motion, and it keeps the Remark's hypothesis that $N_0$ is independent of $B_t$, with $N_0$ integrable so that $E[N_0]$ is defined.
- In statement 1 the process at time $0$ is $N_0e^{\alpha B_0}$, which is $N_0$ almost surely.
- The conclusions (i)–(iii) about $N_t$ as $t\to\infty$ rest on the law of the iterated logarithm ([[Iterated-Logarithm]], Theorem 5.1.2, which the book cites without proof); they are stated and proved in [[Geometric-Brownian-Motion-Asymptotics]]. The Stratonovich solution (5.1.6) is not formalized, since the project has no Stratonovich integral.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.GeometricBrownianMotion`

**Lean:** `AnalysisBase.Stochastic.isContinuousItoProcess_geometricBrownian`, in `AnalysisBase.Stochastic.GeometricBrownianMotion`

```lean
AnalysisBase.Stochastic.isContinuousItoProcess_geometricBrownian.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω) (r α : ℝ)
  {N₀ : Ω → ℝ} (hN₀ : Measurable N₀) {N : NNReal → Ω → ℝ}
  (hN : ∀ (t : NNReal) (ω : Ω), N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * ↑t + α * B t ω)) :
  AnalysisBase.Stochastic.IsContinuousItoProcess N (fun t ω => r * N t ω) (fun t ω => α * N t ω) B ℱ
    P
```

**Proof record:** [[Geometric-Brownian-Motion.proof]]

## Lean dependencies

- [[Continuous-Ito-Process]]
- [[Filtered-Brownian-Motion]]
- [[Filtered-Brownian-Motion-Multidim]]
- [[SDE-Solution]]
<!-- generated:end -->
