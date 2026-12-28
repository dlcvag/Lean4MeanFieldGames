---
type: "definition"
title: "Partial derivatives on the closed rectangle"
summary: "The time and space derivatives of a function, taken within the closed rectangle, so one-sided on its sides."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.partialT", "RankingMFPChallenge.partialX"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, let $f$ be a function on the [[ABGU-Rectangle|closed rectangle]] $\bar\Omega$, and let $z\in\mathbb{R}\times\mathbb{R}$. Write $D_{\bar\Omega}f(z)$ for the derivative of $f$ at $z$ within $\bar\Omega$, a linear map on $\mathbb{R}\times\mathbb{R}$, taken to be $0$ where $f$ is not differentiable within $\bar\Omega$ at $z$. Then
$$
f_t(z) := D_{\bar\Omega}f(z)\,(1,0), \qquad f_x(z) := D_{\bar\Omega}f(z)\,(0,1).
$$
If $T>0$, $f$ is continuously differentiable on $\bar\Omega$ and $z\in\bar\Omega$, these are the usual partial derivatives at interior points and the one-sided derivatives on the sides. For $T\le 0$ no such reading is claimed: for $T=0$ the set $\bar\Omega$ is the segment $\{0\}\times[0,1]$, which does not determine a derivative in time, and $f_t(z)$ is then $0$ for $f(t,x)=t$.

## Why it matters

They give meaning to $u_t$, $u_x$, $\varphi_t$, $\varphi_x$, $\eta_t$, $\eta_x$ at every point of the closed rectangle, including its sides, where the boundary conditions and the positivity conditions are imposed.

## Fidelity

The paper writes $f_t$, $f_x$ for functions in $\mathcal{C}^k(\bar\Omega)$ without saying how derivatives are taken on $\partial\Omega$. The Lean takes the derivative within the closed rectangle (Mathlib's `fderivWithin`), which is the choice recorded in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md` (question 2, accepted on 19 November 2026).

- **Default value.** Both are $0$ where $f$ is not differentiable within $\bar\Omega$. They are applied only with $T>0$, to functions that are $\mathcal{C}^1$ on $\bar\Omega$, at points of $\bar\Omega$, where the derivative within $\bar\Omega$ exists and is unique, since $\bar\Omega$ is then convex with nonempty interior.
- **$T\le 0$.** The derivative within $\bar\Omega$ is not unique for $T=0$, and Mathlib's `fderivWithin` then takes the value $0$ when $0$ is a derivative. Every theorem assumes $T>0$.
- **Outside the rectangle** the values are meaningless and are never used.
- **$T$.** The derivative depends on $T$ through the set $\bar\Omega$, so $T$ is an argument.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.partialT`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.partialT (T : ℝ) (f : RankingMFPChallenge.SpaceTime → ℝ)
  (z : RankingMFPChallenge.SpaceTime) : ℝ
```

## Lean dependencies

- [[ABGU-Rectangle]]
<!-- generated:end -->
