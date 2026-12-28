---
type: "definition"
title: "The characteristic operator of an Itô diffusion"
summary: "The characteristic operator 𝒜 of a diffusion X is 𝒜 f(x) = lim (E^x[f(X_{τ_U})] - f(x)) / E^x[τ_U] as the open sets U ∋ x shrink to x, where τ_U is the first exit time from U. If E^x[τ_U] = ∞ for every open U ∋ x, it is 0 by definition. A point x is a trap if X started at x never leaves it (Øksendal, Definitions 7.5.1 and 7.5.2)."
tags: ["analysis", "stochastic", "diffusion", "characteristic-operator", "generator", "first-exit-time", "oksendal"]
aliases: ["Oksendal Definition 7.5.1", "Oksendal Definition 7.5.2", "characteristic operator", "trap of a diffusion"]
lean: ["AnalysisBase.Stochastic.HasCharacteristicOperatorAt", "AnalysisBase.Stochastic.HasCharacteristicOperatorAt.mk", "AnalysisBase.Stochastic.IsTrap"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X=(X_t)_{t\ge0}$ be a process on $(\Omega,P)$ with values in a topological space $E$, started at the point $x\in E$, and let $f:E\to\mathbb R$. For an open set $U\ni x$ let $\tau_U=\inf\{t>0\,;\,X_t\notin U\}$ ([[First-Exit-Time]]). The characteristic operator of $X$ at $x$ is defined only when $E[\tau_U]>0$ for every open $U\ni x$, so that the quotient below never divides by $0$.

1. Suppose that $E[\tau_U]\lt\infty$ for some open $U\ni x$, and that for every open $U\ni x$ inside some neighbourhood of $x$, $\tau_U\lt\infty$ almost surely and $E[f(X_{\tau_U})]$ exists. The **characteristic operator** $\mathcal A$ of $X$ at $f$ and $x$ is
$$\mathcal Af(x)=\lim_{U\downarrow x}\frac{E[f(X_{\tau_U})]-f(x)}{E[\tau_U]},\qquad(7.5.1)$$
if this limit exists in $\mathbb R$. It is the limit over the open sets $U\ni x$ that shrink to $x$: for every $\varepsilon>0$ there is a neighbourhood $V$ of $x$ such that the quotient is within $\varepsilon$ of the limit for every open $U$ with $x\in U\subseteq V$.
2. If $E[\tau_U]=\infty$ for every open $U\ni x$, then $\mathcal Af(x)=0$ by definition.

For a diffusion, started at each point $x$ in turn, $\mathcal D_{\mathcal A}$ is the set of the functions $f$ for which $\mathcal Af(x)$ is defined at every $x$.

The point $x$ is a **trap** for $X$ if $P(X_t=x\text{ for all }t)=1$.

## Why it matters

The characteristic operator compares a diffusion with itself at exit times, and not at fixed times as the generator does ([[Ito-Diffusion-Generator]]). So it is local, it is defined for every $C^2$ function, with no condition at infinity, and it fits the Dirichlet problem (Chapter 9). Both operators are $L$ on $C^2$ functions with compact support ([[Ito-Diffusion-Characteristic-Operator-Formula]]).

## Behaviour

In Lean it is the predicate `HasCharacteristicOperatorAt X P f x a : Prop`, which says that $\mathcal Af(x)$ is defined and is `a`, like `HasGeneratorAt`. It is a structure with the field `lintegral_firstExitTime_pos`, which asks that $E[\tau_U]>0$ for every open $U\ni x$, the fields `ae_firstExitTime_ne_top`, `eventually_integrable` and `tendsto`, which ask for a condition only in case 1, and `eq_zero`, which is case 2. Exactly one of the two cases holds. The limit $U\downarrow x$ is the limit along the filter `(𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U}`.

If $x$ has a countable basis of neighbourhoods, as in $\mathbb R^n$, the limit along this filter is $a$ if and only if the quotients for $U_k$ tend to $a$ for every sequence of open sets $U_k\ni x$ that are in any given neighbourhood of $x$ from some $k$ on. It is enough to take decreasing sequences: each open $U_k\ni x$ contains a ball around $x$, so such a sequence has a decreasing subsequence.

If $E[\tau_U]\lt\infty$ for one $U$, then the same holds for every open set inside it. For a process with almost surely continuous paths started at $x$ on a probability space, $\tau_U>0$ almost surely and so $E[\tau_U]>0$, which is why the book needs no such condition. For a process that may leave every $U\ni x$ at once it is a condition: on a one-point space, the process $X_0=0$ and $X_t=1$ for $t>0$ in $\mathbb R$ has $\tau_U=0$ for every $U\subseteq(-1/2,1/2)$, so the quotient would be $0/0$, which is $0$ in Lean, and without the condition $\mathcal Af(0)=0$ would hold for $f(y)=y$ (Codex's comparison of 19 December 2026). With it, $\mathcal Af(0)$ is not defined for this process. The expectation $E[\tau_U]$ is the lower Lebesgue integral, with values in $[0,\infty]$.

In Lean $X_{\tau_U}$ is $X$ at the time `untopA` gives, which is an arbitrary fixed time where $\tau_U=\infty$. In case 1 the field `ae_firstExitTime_ne_top` makes $\tau_U\lt\infty$ almost surely for small $U$, so $E[f(X_{\tau_U})]$ and the limit do not depend on that time. A finite lower integral $E[\tau_U]$ does not give this alone when $\tau_U$ is not measurable: Codex's comparison of 20 December 2026 builds a process, on countably many copies of $(1,2)$ with the countable–cocountable measure, whose lower integral of $\tau_U$ is $1$ for every small $U$ but which stays in $U$ forever on a non-null set, and for which the limit exists when the time at $\infty$ is $3$ and not when it is $0$. That process fails the field. For an Itô diffusion $\tau_U$ is almost surely measurable, so a finite $E[\tau_{U_0}]$ gives $\tau_U\le\tau_{U_0}\lt\infty$ almost surely for every $U\subseteq U_0$.

For example, for $X_t=x+t$ in $\mathbb R$ and $U=(x-r,x+s)$ one has $\tau_U=s$ and $f(X_{\tau_U})=f(x+s)$, so $\mathcal Af(x)$ is the right derivative of $f$ at $x$. If $X_t=x$ for all $t$, then $\tau_U=\infty$ for every $U$ and $\mathcal Af(x)=0$ for every $f$.

## Fidelity

Øksendal (6th edition), Definition 7.5.1, printed p. 129: the characteristic operator $\mathcal A=\mathcal A_X$ of an Itô diffusion $\{X_t\}$ is $\mathcal Af(x)=\lim_{U\downarrow x}\frac{E^x[f(X_{\tau_U})]-f(x)}{E^x[\tau_U]}$ (7.5.1). The limit is along open sets $U_k$ with $U_{k+1}\subset U_k$ and $\bigcap_kU_k=\{x\}$, and $\tau_U=\inf\{t>0;X_t\notin U\}$ is the first exit time. $\mathcal D_{\mathcal A}$ is the set of the $f$ for which (7.5.1) exists at every $x\in\mathbb R^n$ and along every such $\{U_k\}$. At a point $x$ with $E^x[\tau_U]=\infty$ for all open $U\ni x$, the book sets $\mathcal Af(x)=0$. Definition 7.5.2, p. 129: "A point $x\in\mathbb R^n$ is called a trap for $\{X_t\}$ if $Q^x(\{X_t=x\text{ for all }t\})=1$." Differences, all deliberate and to be confirmed by the owner:

- *$U\downarrow x$.* The sets shrink to $x$: they are in any given neighbourhood of $x$ from some $k$ on. The book's words ask only for a decreasing sequence with intersection $\{x\}$, which can keep points far from $x$. With that reading Theorem 7.5.4 is false (row 7 of the misprint list): for Brownian motion in the plane, $x=0$, $f(y)=e^{|y|^2}$ and $U_k=\{|y|\lt1/k\}\cup\{y_1>0,\ 0\lt y_2\lt1/k\}$, one has $E[\tau_{U_k}]\le k^{-2}$ and $E[f(X_{\tau_{U_k}})]=\infty$ for every $k$. The book's proof of the theorem uses that $\sup_{y\in U}|Lf(x)-Lf(y)|\to0$ as $U\downarrow x$, which is true for sets that shrink to $x$.
- *The existence of $E[f(X_{\tau_U})]$* for small $U$ is a condition. The book leaves it to the reader.
- The predicate is for one process $X$ and one point $x$. That $X_0=x$ is a hypothesis of the theorems, through [[Ito-Diffusion]], and not part of the predicate.
- $X$ is any process, with values in any topological space. The trap is defined for the process started at $x$.
- *$E[\tau_U]>0$ for every open $U\ni x$* is a condition of the definition, added on 20 December 2026 when the owner accepted Codex's objection above. Since $\tau_U$ decreases with $U$, this is the same as asking it for every small $U$. It holds for every Itô diffusion, whose paths are almost surely continuous (`lintegral_firstExitTime_pos_of_isItoDiffusion`), so it restricts nothing in the book's setting.
- *$\tau_U\lt\infty$ almost surely for small $U$*, in case 1, is a condition of the definition, added on 20 December 2026 when the owner accepted Codex's objection of that day (ruling ST10 of `docs/STOCHASTIC_PLAN.md`). The book's diffusions satisfy it, and the book takes it for granted when it writes $X_{\tau_U}$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.HasCharacteristicOperatorAt`, in `AnalysisBase.Spec.Stochastic.CharacteristicOperator`

```lean
AnalysisBase.Stochastic.HasCharacteristicOperatorAt.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  {mΩ : MeasurableSpace Ω} [TopologicalSpace E] (X : NNReal → Ω → E) (P : MeasureTheory.Measure Ω)
  (f : E → ℝ) (x : E) (a : ℝ) : Prop
```

## Lean dependencies

- [[First-Exit-Time]]
<!-- generated:end -->
