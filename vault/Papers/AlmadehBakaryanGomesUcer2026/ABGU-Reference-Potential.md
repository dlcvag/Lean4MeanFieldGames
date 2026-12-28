---
type: "definition"
title: "The reference potential"
summary: "The linear interpolation in time between the distribution functions of the initial and terminal densities."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.phi0"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, $m_0,m_T:\mathbb{R}\to\mathbb{R}$, and $z=(t,x)$ a [[ABGU-Rectangle|space-time point]]. The **reference potential** is
$$
\varphi^0(t,x) := \frac{T-t}{T}\int_0^x m_0(y)\,dy + \frac{t}{T}\int_0^x m_T(y)\,dy ,
$$
with the convention that a quotient by $0$ is $0$, and where each integral is taken to be $0$ when its integrand is not integrable on the interval between $0$ and $x$. So $\varphi^0$ is the reference potential of the paper only for $T\ne0$ (the paper has $T>0$) and where $m_0$ and $m_T$ are integrable on that interval, as they are when they are continuous. Otherwise it need not be: for $T=0$ and $m_0=m_T=1$ the formula reads $0/0$ and $\varphi^0(0,1/2)=0$; and for $T=1$ and $m_0(y)=m_T(y)=1/y$ for $y>0$, $0$ otherwise, the integrals over $(0,1/2)$ diverge and $\varphi^0(1/2,1/2)=0$.

## Why it matters

It is the boundary datum of the associated problem [[ABGU-Classical-Potential]], of the test class [[ABGU-Test-Potential]] and of the weak formulation [[ABGU-Weak-Solution]].

## Fidelity

This is `defining phi^0`, `main.tex`, l. 319.

- **Division by $T$.** Lean's division by $0$ is $0$, so $\varphi^0=0$ for $T=0$. Every theorem assumes $T>0$.
- **Integrals.** Under [[ABGU-Boundary-Data|Assumption 2]] the integrands are continuous on $[0,1]$. The definition itself asks for nothing; for $x$ outside $[0,1]$ the value is never used.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.phi0`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.phi0 (T : ℝ) (m₀ mT : ℝ → ℝ) (z : RankingMFPChallenge.SpaceTime) : ℝ
```

## Lean dependencies

- [[ABGU-Rectangle]]
<!-- generated:end -->
