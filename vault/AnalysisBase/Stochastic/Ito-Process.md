---
type: "definition"
title: "One-dimensional Itô processes"
summary: "X is the Itô process dX_t = u dt + v dB_t when X_t = X_0 + ∫_0^t u ds + ∫_0^t v dB_s almost surely for each t, with v in the class W(0, T) for every T and u jointly measurable, adapted and almost surely integrable on every [0, t] (Øksendal, Definition 4.1.1)."
tags: ["analysis", "stochastic", "ito-process", "oksendal"]
aliases: ["Oksendal Definition 4.1.1", "Ito process", "stochastic integral (Oksendal)"]
lean: ["AnalysisBase.Stochastic.IsItoProcess", "AnalysisBase.Stochastic.IsItoProcess.mk"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $X,u,v,B:[0,\infty)\times\Omega\to\mathbb R$. Then $X$ is the **Itô process** $dX_t=u\,dt+v\,dB_t$ if

1. $v\in\mathcal W(0,T)$ for every $T\ge0$ ([[Ito-Class-W]]);
2. $u$ is jointly measurable and adapted to $(\mathcal F_t)$;
3. almost surely, $\int_0^t|u(s,\omega)|\,ds<\infty$ for all $t\ge0$ (4.1.5);
4. for each $t\ge0$, almost surely,
$$X_t=X_0+\int_0^tu(s,\omega)\,ds+\int_0^tv(s,\omega)\,dB_s,\qquad(4.1.3)$$
where the last integral is the integral (3.3.1) on $\mathcal W(0,t)$ ([[Ito-Integral-W]]).

The integrals in $ds$ over $[0,t]$ are taken with Lebesgue measure on $[0,t]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

Itô processes are the class on which Øksendal's Itô formula (Theorem 4.1.2) acts: a smooth function of an Itô process is again an Itô process. Solutions of stochastic differential equations (Chapter 5) are Itô processes.

## Behaviour

In Lean it is `IsItoProcess X u v B ℱ P : Prop`, a structure with one field for each condition. When $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), started at $0$ and jointly measurable, $\tfrac12B_t^2$ is the Itô process $\tfrac12\,dt+B_t\,dB_t$ ([[Ito-Process-Brownian-Square]]), and $tB_t$ is the Itô process $B_t\,dt+t\,dB_t$ ([[Ito-Process-Time-Brownian]]).

## Fidelity

Øksendal (6th edition), Definition 4.1.1, printed p. 44: for a one-dimensional Brownian motion $B_t$ on $(\Omega,\mathcal F,P)$, an Itô process, or stochastic integral, is a process of the form $X_t=X_0+\int_0^tu(s,\omega)ds+\int_0^tv(s,\omega)dB_s$ (4.1.3). Here $v\in\mathcal W_{\mathcal H}$, so that $P[\int_0^tv(s,\omega)^2ds<\infty$ for all $t\ge0]=1$ (4.1.4; Definition 3.3.2), and $u$ is adapted to the $\mathcal H_t$ of (ii)', Section 3.3, with $P[\int_0^t|u(s,\omega)|ds<\infty$ for all $t\ge0]=1$ (4.1.5). Differences, all deliberate and to be confirmed by the owner:

- The filtration $(\mathcal F_t)$ is a parameter, in the role of the book's $\mathcal H_t$, and the theorems assume that $B$ is a Brownian motion for it, as for [[Ito-Integral]] and [[Ito-Integral-W]].
- $\mathcal W_{\mathcal H}=\bigcap_{T>0}\mathcal W_{\mathcal H}(0,T)$ (Definition 3.3.2) is written `∀ T, v ∈ itoClassW ℱ P 0 T`; the case $T=0$ adds nothing. The book's (4.1.4), with "for all $t$" inside the probability, follows, since $\int_0^tv^2\,ds$ increases with $t$ and countably many $T$ suffice; it is not a separate condition.
- The book asks only that $u$ be adapted. Condition 2 also asks that $u$ be jointly measurable, condition (i) of Definition 3.1.4, so that each path $s\mapsto u(s,\omega)$ is measurable and $\int_0^tu\,ds$ is a Lebesgue integral.
- (4.1.5) is a lower Lebesgue integral of $|u|$ (`∫⁻ s, ‖u s ω‖ₑ ∂(timeVolume 0 t)`), with "for all $t$" inside, as in the book. Off a null set the Bochner integral $\int_0^tu\,ds$ in (4.1.3) is then a true integral, not the junk value $0$.
- (4.1.3) holds almost surely for each $t$, not for all $t$ at once: the integral (3.3.1) is a random variable defined up to a null set for each interval $[0,t]$. The book's continuous version of $t\mapsto\int_0^tv\,dB$ on $\mathcal W$ exists when almost every path of $B$ is continuous ([[Ito-Integral-W-Continuous-Version]] on each $[0,T]$, [[Ito-Integral-W-Local-Martingale]] on $[0,\infty)$), but this definition doesn't use it.
- Nothing is asked of $X$ beyond (4.1.3): $X_0$ is any function on $\Omega$, and $X$ need not be measurable, adapted or continuous in $t$. The book tacitly takes $X$ to be the continuous version of the right side of (4.1.3), which is adapted. The Itô formula (Theorem 4.1.2) needs this, for $\partial_xg(t,X_t)\,v$ to lie in $\mathcal W(0,T)$. The owner ruled that the theorem takes it as a hypothesis and that this definition stays as it is; [[Continuous-Ito-Process]] names the Itô processes that have these properties.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.IsItoProcess`, in `AnalysisBase.Spec.Stochastic.ItoProcess`

```lean
AnalysisBase.Stochastic.IsItoProcess.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (X u v B : NNReal → Ω → ℝ) (ℱ : MeasureTheory.Filtration NNReal mΩ)
  (P : MeasureTheory.Measure Ω) : Prop
```

## Lean dependencies

- [[Ito-Class]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
<!-- generated:end -->
