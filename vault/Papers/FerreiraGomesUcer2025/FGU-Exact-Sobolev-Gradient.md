---
type: "definition"
title: "Sobolev functions on the torus, in the exact form"
summary: "A function and its weak gradient, both in L^p of the cube, tested against smooth periodic functions."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.SmoothPeriodic", "StationaryMFGExact.SmoothPeriodic.mk", "StationaryMFGExact.SmoothPeriodic.toFun", "StationaryMFGExact.SmoothPeriodic.gradient", "StationaryMFGExact.HasSobolevGradient", "StationaryMFGExact.HasSobolevGradient.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $Q$ be the [[FGU-Exact-Torus|unit cube]] with its Lebesgue measure.

A **test function** is a $C^\infty$ [[FGU-Exact-Torus|periodic]] function $\varphi : \mathbb{R}^d \to \mathbb{R}$. Its **gradient** is the classical one, $D\varphi = (\partial_1\varphi, \dots, \partial_d\varphi)$.

Let $1 \le p \le \infty$, let $u$ be a field and $Du$ a gradient field. Then $Du$ is a **Sobolev gradient of $u$ with exponent $p$** if $u \in L^p(Q)$, every component $D_iu$ is in $L^p(Q)$, and for every test function $\varphi$ and every $i$,
$$
\int_Q D_iu \, \varphi \, dx = -\int_Q u \, \partial_i\varphi \, dx .
$$

## Why it matters

It says that $u \in W^{1,p}(\mathbb{T}^d)$ with weak gradient $Du$, the space of the value function in the paper.

## Fidelity

This is $W^{1,p}(\mathbb{T}^d)$. Periodic test functions, rather than functions with compact support in the open cube, are what make $u$ a Sobolev function on the torus, with no jump across opposite faces.

- **Integrals.** Lean's integral of a function that isn't integrable is $0$. Here $u$ and $D_iu$ are in $L^p(Q)$ with $p \ge 1$ on a cube of measure one, and $\varphi$ and $\partial_i\varphi$ are bounded, so both integrands are integrable. Lean's definition accepts any $p \in [0,\infty]$; the theorems use it only for $p \ge 1$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGExact.SmoothPeriodic`, in `Papers.FerreiraGomesUcer2025.Spec.Exact`

```lean
StationaryMFGExact.SmoothPeriodic (d : ℕ) : Type
```

## Lean dependencies

- [[FGU-Exact-Torus]]
<!-- generated:end -->
