---
type: "definition"
title: "First exit times"
summary: "The first exit time of a path w from a set H after the time a is inf {t > a ; w_t ∉ H}, with values in [0, ∞]. For a process X, the first exit time from H is τ_H = inf {t > 0 ; X_t ∉ H}, and τ_H^α = inf {t > α ; X_t ∉ H} is the first exit time after a random time α (Øksendal, Example 7.2.2 and p. 122)."
tags: ["analysis", "stochastic", "stopping-time", "diffusion", "oksendal"]
aliases: ["Oksendal first exit time", "first exit time from a set", "exit time after a time"]
lean: ["AnalysisBase.Stochastic.firstExitTime"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a set, $H\subseteq E$ and $a\ge0$. The **first exit time from $H$ after $a$** of a path $w:[0,\infty)\to E$ is
$$\tau_H^a(w)=\inf\{t>a\;;\;w_t\notin H\}\in[0,\infty],$$
with $\inf\emptyset=\infty$. For a process $X$ with values in $E$, the **first exit time from $H$** is
$$\tau_H=\inf\{t>0\;;\;X_t\notin H\},$$
which at $\omega$ is $\tau_H^0$ of the path $t\mapsto X_t(\omega)$. If $\alpha$ is a random time and $\alpha(\omega)=a\lt\infty$, then $\tau_H^\alpha=\inf\{t>\alpha\;;\;X_t\notin H\}$ is, at $\omega$, the time $\tau_H^a$ of this path.

## Why it matters

The place where a diffusion leaves a domain $D$ is where the boundary values of a Dirichlet problem are read: the book's solution is $E^x[\phi(X_{\tau_D})]$ (Chapter 9). Dynkin's formula (Section 7.4) and the mean value property ([[Ito-Diffusion-Hitting-Distribution]]) are about the same times.

## Behaviour

In Lean it is `firstExitTime H a w : WithTop ℝ≥0`, for `H : Set E`, `a : ℝ≥0` and `w : ℝ≥0 → E`, the infimum in `WithTop ℝ≥0` of the times `t` with `a < t` and `w t ∉ H`. So $\tau_H(\omega)$ is `firstExitTime H 0 fun t ↦ X t ω`, a function with the type of Mathlib's stopping times.

- $\tau_H^a(w)\lt t$ exactly when $w_s\notin H$ for some $s$ with $a\lt s\lt t$. The infimum need not be attained: for $w_t=t$ and $H=[0,1]$, $\tau_H^0(w)=1$ and $w_1\in H$. So $\{\tau_H^a\le t\}$ has no such description.
- The inequality $t>a$ is strict. For $w_t=t$ and $H=(0,\infty)$ the path is outside $H$ at time $0$, and $\tau_H^0(w)=\infty$. Mathlib's `hittingAfter X Hᶜ a` is the infimum over $t\ge a$, which is $0$ here for $a=0$. The two agree when $w_a\in H$.

## Fidelity

Øksendal (6th edition), Example 7.2.2, printed p. 119, defines the first exit time $\tau_U:=\inf\{t>0;X_t\notin U\}$ of an open $U\subset\mathbb R^n$ and shows that it is a stopping time for $\{\mathcal M_t\}$; the same formula, $\tau_H=\inf\{t>0;X_t\notin H\}$, defines the exit time from an arbitrary $H\subset\mathbb R^n$. Page 122 uses, for a second stopping time $\alpha$ and $g$ bounded and continuous, $\eta=g(X_{\tau_H})\mathcal X_{\{\tau_H\lt\infty\}}$ and $\tau_H^\alpha=\inf\{t>\alpha;X_t\notin H\}$. Differences, all deliberate and to be confirmed by the owner:

- The definition is for one path, and one function gives both $\tau_H$ and $\tau_H^\alpha$. The book's times are its values at the paths of $X$.
- $\tau_H^\alpha$ is defined at the $\omega$ with $\alpha(\omega)\lt\infty$ only. Where $\alpha=\infty$ the book's set of times is empty and $\tau_H^\alpha=\infty$.
- The paths have values in any set $E$, not only in $\mathbb R^n$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.firstExitTime`, in `AnalysisBase.Spec.Stochastic.FirstExitTime`

```lean
AnalysisBase.Stochastic.firstExitTime.{u_1} {E : Type u_1} (H : Set E) (a : NNReal)
  (w : NNReal → E) : WithTop NNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
