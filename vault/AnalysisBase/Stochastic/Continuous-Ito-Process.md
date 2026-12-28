---
type: "definition"
title: "Continuous Itô processes"
summary: "X is a continuous Itô process dX_t = u dt + v dB_t when it is an Itô process (Øksendal, Definition 4.1.1) that is jointly measurable in (t, ω), adapted to the filtration, and has almost every path continuous: the properties of the book's Itô processes, whose integrals are t-continuous versions, that Itô's formula uses."
tags: ["analysis", "stochastic", "ito-process", "oksendal"]
aliases: ["continuous Ito process", "Ito process with continuous paths"]
lean: ["AnalysisBase.Stochastic.IsContinuousItoProcess", "AnalysisBase.Stochastic.IsContinuousItoProcess.mk"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $X,u,v,B:[0,\infty)\times\Omega\to\mathbb R$. Then $X$ is a **continuous Itô process** $dX_t=u\,dt+v\,dB_t$ if

1. $X$ is the Itô process $dX_t=u\,dt+v\,dB_t$ ([[Ito-Process]]);
2. $(t,\omega)\mapsto X_t(\omega)$ is jointly measurable;
3. $X$ is adapted to $(\mathcal F_t)$: each $X_t$ is $\mathcal F_t$-measurable;
4. almost every path $t\mapsto X_t(\omega)$ is continuous.

## Why it matters

These are the Itô processes the book computes with. It takes the integral in (4.1.3) to be a $t$-continuous version, so its Itô processes are adapted and have continuous paths, and Itô's formula ([[Ito-Formula]]) uses both: adaptedness for the new drift to be adapted, and continuity to bound each path on $[0,t]$. The solutions of stochastic differential equations (Chapter 5) are processes of this kind.

## Behaviour

In Lean it is `IsContinuousItoProcess X u v B ℱ P : Prop`, a structure that extends `IsItoProcess X u v B ℱ P` with the fields `measurable`, `adapted` and `ae_continuous`. The class is stable under Itô's formula: if $B$ is a Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), jointly measurable and with almost every path continuous, $X$ is a continuous Itô process and $g$ is $C^2$ on $[0,\infty)\times\mathbb R$, then $g(t,X_t)$ is a continuous Itô process, with the drift and diffusion of [[Ito-Formula]] (`AnalysisBase.Stochastic.isContinuousItoProcess_comp`). The class is not empty: under the same hypotheses on $B$, $\tfrac12B_t^2$ is a continuous Itô process with $u=\tfrac12$ and $v=B$ (`AnalysisBase.Stochastic.isContinuousItoProcess_brownian_sq`, from [[Ito-Process-Brownian-Square]]), and such a $B$ exists ([[Brownian-Motion-Existence]]).

## Fidelity

Øksendal (6th edition), Definition 4.1.1, printed p. 44, defines an Itô process by (4.1.3)–(4.1.5) and asks nothing more of $X$, but p. 33, after the proof of Theorem 3.2.5, says: the book fixes the convention that $\int_0^tf(s,\omega)dB_s(\omega)$ always denotes a $t$-continuous version. So the book's $X$ is adapted and has continuous paths. The book has no separate name for this class. Here [[Ito-Process]] stays as the book's Definition 4.1.1, as the owner ruled, and this structure adds the three properties that Itô's formula takes as hypotheses. Differences, all deliberate and to be confirmed by the owner:

- Only almost every path is continuous, not every path, as in the hypotheses of [[Ito-Formula]]: the integral (3.3.1) is defined up to a null set for each $t$.
- Joint measurability is asked separately. An adapted process with every path continuous is jointly measurable, but one with only almost every path continuous need not be.
- The name is this project's. Only the one-dimensional class is defined. An $n$-dimensional analogue, extending [[Ito-Process-Multidim]] with the same three fields, awaits the owner's confirmation.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.IsContinuousItoProcess`, in `AnalysisBase.Spec.Stochastic.ContinuousItoProcess`

```lean
AnalysisBase.Stochastic.IsContinuousItoProcess.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (X u v B : NNReal → Ω → ℝ) (ℱ : MeasureTheory.Filtration NNReal mΩ)
  (P : MeasureTheory.Measure Ω) : Prop
```

## Lean dependencies

- [[Ito-Process]]
<!-- generated:end -->
