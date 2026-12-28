---
type: "definition"
title: "The torus, in the exact form"
summary: "The half-open unit cube with its Lebesgue measure, periodic functions, and the Euclidean norm."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.Point", "StationaryMFGExact.Field", "StationaryMFGExact.Gradient", "StationaryMFGExact.euclNorm", "StationaryMFGExact.IsPeriodic", "StationaryMFGExact.UnitCube", "StationaryMFGExact.cubeMeasure"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Fix $d \in \mathbb{N}$. The **coordinate space** is $\mathbb{R}^d$, a **field** is a function $\mathbb{R}^d \to \mathbb{R}$, and a **gradient field** is a function $\mathbb{R}^d \to \mathbb{R}^d$.

- The **Euclidean norm** of $q \in \mathbb{R}^d$ is $\lvert q\rvert = \bigl(\sum_i q_i^2\bigr)^{1/2}$.
- A field $f$ is **periodic** if $f(x + k) = f(x)$ for every $x \in \mathbb{R}^d$ and $k \in \mathbb{Z}^d$.
- The **unit cube** is $Q = [0,1)^d$, and its measure is Lebesgue measure restricted to $Q$.

## Why it matters

These are the domain and the norm of the exact statements [[FGU-Exact-Theorem-Simple-Power-Growth]], [[FGU-Exact-Theorem-Congestion-Growth]] and [[FGU-Exact-Theorem-Weak-Growth]].

## Fidelity

The paper works on the torus $\mathbb{T}^d$ with the Euclidean norm.

- **The torus.** Each point of $\mathbb{T}^d$ has exactly one representative in $[0,1)^d$, and Lebesgue measure on $\mathbb{T}^d$ corresponds to Lebesgue measure on the cube. So a function on $\mathbb{T}^d$, up to null sets, is a function on the cube up to null sets. Statements that use only the cube's measure make no assumption about values outside it. The topology of the torus enters only through periodic test functions, in [[FGU-Exact-Sobolev-Gradient]].
- **The norm.** Lean's own norm on `Fin d → ℝ` is the maximum norm. The exact statements don't use it for a growth bound: they write `euclNorm`. Notions such as continuity, differentiability and integrability are the same for both norms.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGExact.Point`, in `Papers.FerreiraGomesUcer2025.Spec.Exact`

```lean
StationaryMFGExact.Point (d : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
