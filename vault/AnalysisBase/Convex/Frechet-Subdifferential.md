---
type: "definition"
title: "Fréchet subdifferential"
summary: "The set of all Fréchet subgradients of u at x, written D⁻u(x)."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.frechetSubdiff"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

For a real inner product space $E$, a function $u : E \to \mathbb{R}$ and $x \in E$, the **Fréchet subdifferential** is the set
$$
D^-u(x) = \{ p \in E : p \text{ is a Fréchet subgradient of } u \text{ at } x \},
$$
see [[Frechet-Subgradient]]. Its mirror is [[Frechet-Superdifferential]].

## Why it matters

It is the set over which the supersolution inequality of a static Hamilton–Jacobi equation is required, see [[Static-Viscosity-Supersolution]]. It is the local object, distinct from the global convex subdifferential [[Subdifferential]].

## Behaviour

The set can be empty (for $u(y) = -\lvert y \rvert$ on $\mathbb{R}$ at $0$), a single point (at a point of differentiability), or larger (for $u(y) = \lvert y \rvert$ at $0$ it is $[-1, 1]$). It depends only on $u$ near $x$.

## Fidelity

Tran (2021), Definition 1.7, `chapter1-HJ.tex`, lines 392–399. The book's $D^-u(x)$ is defined by a lower limit $\ge 0$ for $u$ on an open $\Omega \subset \mathbb{R}^n$. The Lean uses the equivalent $\varepsilon$-form of [[Frechet-Subgradient]] on a real inner product space with $u$ defined on the whole space; the equivalence is proved in [[Frechet-Differentials-Limsup-Characterization]]. There is no other difference.

Vacuity check: the set is a set-builder over a predicate with no derivative, integral, infimum, supremum or division, so no junk value arises, and the examples show it is neither always empty nor always everything.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.frechetSubdiff`, in `AnalysisBase.Spec.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.frechetSubdiff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (u : E → ℝ) (x : E) : Set E
```

## Lean dependencies

None with notes.
<!-- generated:end -->
