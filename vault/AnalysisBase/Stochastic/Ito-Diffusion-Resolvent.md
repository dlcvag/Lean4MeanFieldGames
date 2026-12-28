---
type: "definition"
title: "The resolvent operator of an Itô diffusion"
summary: "For α > 0 and a bounded continuous function g, the resolvent operator of a diffusion X is R_α g(x) = E^x[∫_0^∞ e^{-αt} g(X_t) dt] (Øksendal, Definition 8.1.2)."
tags: ["analysis", "stochastic", "diffusion", "resolvent", "semigroup", "oksendal"]
aliases: ["Oksendal Definition 8.1.2", "Oksendal (8.1.7)", "resolvent of a diffusion"]
lean: ["AnalysisBase.Stochastic.diffusionResolvent"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,P)$ be a probability space, let $E$ be a measurable space, and let $X^y$, $y\in E$, be processes on $(\Omega,P)$ with values in $E$, with $X^y$ started at $y$, each jointly measurable in $(t,\omega)$, as an Itô diffusion is. Write $E^x$ for the expectation for the process $X^x$. For $\alpha>0$ and a bounded measurable function $g:E\to\mathbb R$, such as a bounded continuous one, the **resolvent operator** $R_\alpha$ of the family is
$$R_\alpha g(x)=E^x\Big[\int_0^\infty e^{-\alpha t}g(X_t)\,dt\Big].\qquad(8.1.7)$$

## Why it matters

For an Itô diffusion with generator $A$, $R_\alpha$ is the inverse of $\alpha-A$ ([[Ito-Diffusion-Resolvent-Generator]]). So $u=R_\alpha g$ solves the equation $\alpha u-Au=g$ in the whole space. It is the expected discounted total of the running reward $g$ along the diffusion, at the discount rate $\alpha$.

## Behaviour

For $|g|\le M$ the integrand $(t,\omega)\mapsto e^{-\alpha t}g(X^x_t(\omega))$ is jointly measurable and at most $Me^{-\alpha t}$, so the inner integral exists and is at most $M/\alpha$ in absolute value, $R_\alpha g(x)$ exists, and $|R_\alpha g(x)|\le M/\alpha$. By Fubini's theorem $R_\alpha g(x)=\int_0^\infty e^{-\alpha t}E^x[g(X_t)]\,dt$, the Laplace transform of $t\mapsto E^x[g(X_t)]$.

For example, $R_\alpha1=1/\alpha$. If $X^y_t=y+t$ in $\mathbb R$, then $R_\alpha g(x)=\int_x^\infty e^{-\alpha(s-x)}g(s)\,ds$, and $u=R_\alpha g$ solves $\alpha u-u'=g$.

In Lean it is the function `diffusionResolvent X P α g` of $x$, for a family `X : E → ℝ≥0 → Ω → E`, and any real `α` and function `g`. The integrals are Bochner integrals, with the value $0$ where the integrand is not integrable, so the definition has its meaning for $\alpha>0$, bounded measurable $g$ and jointly measurable processes, the domain of the Statement, and is a total function outside it. Joint measurability is needed: on a one-point space, with $V\subseteq(1,2)$ not Lebesgue measurable, the process $X^y_t=y+1_V(t)$ has a measurable $X^y_t$ at every time, but for $g(z)=\max(0,\min(z,1))$ and $\alpha=1$ the path $t\mapsto e^{-t}g(X^0_t)=e^{-t}1_V(t)$ is not integrable, and Lean's integral gives $0$ where the book's expression has no value (Codex's comparison of 19 December 2026).

## Fidelity

Øksendal (6th edition), Definition 8.1.2, printed p. 143: "For $\alpha>0$ and $g\in C_b(\mathbb R^n)$ we define the resolvent operator $R_\alpha$ by $R_\alpha g(x)=E^x\big[\int_0^\infty e^{-\alpha t}g(X_t)dt\big]$. (8.1.7)" Differences, all deliberate and to be confirmed by the owner:

- *The measures $P^x$.* The book's $E^x$ is the expectation for the law of the diffusion started at $x$. Here the diffusions started at the different points are a family of processes on one probability space, as in the other statements of Chapters 7 and 8 ([[Ito-Diffusion-Homogeneity]]).
- The conditions $\alpha>0$, $g\in C_b$ and the joint measurability of the processes are not part of the definition in Lean. They are hypotheses of the theorems, which assume Itô diffusions ([[Ito-Diffusion]]), jointly measurable by definition. The book's processes are Itô diffusions, so the Statement restricts nothing in its setting.
- The state space is any type $E$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.diffusionResolvent`, in `AnalysisBase.Spec.Stochastic.DiffusionResolvent`

```lean
AnalysisBase.Stochastic.diffusionResolvent.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  {mΩ : MeasurableSpace Ω} (X : E → NNReal → Ω → E) (P : MeasureTheory.Measure Ω) (α : ℝ)
  (g : E → ℝ) (x : E) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
