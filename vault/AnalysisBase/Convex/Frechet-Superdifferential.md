---
type: "definition"
title: "Fréchet superdifferential"
summary: "The set of all Fréchet supergradients of u at x, written D⁺u(x)."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.frechetSuperdiff"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

For a real inner product space $E$, a function $u : E \to \mathbb{R}$ and $x \in E$, the **Fréchet superdifferential** is the set
$$
D^+u(x) = \{ p \in E : p \text{ is a Fréchet supergradient of } u \text{ at } x \},
$$
see [[Frechet-Supergradient]]. Its mirror is [[Frechet-Subdifferential]].

## Why it matters

It is the set over which the subsolution inequality of a static Hamilton–Jacobi equation is required, see [[Static-Viscosity-Subsolution]]. Its properties are: $D^+u(x) = -D^-(-u)(x)$ ([[Frechet-Superdifferential-Negation]]), it is convex ([[Frechet-Differentials-Convex]]), it is $\{\nabla u(x)\}$ where $u$ is differentiable ([[Frechet-Differentials-Differentiability]]), and for continuous $u$ it is nonempty on a dense set ([[Frechet-Differentials-Dense]]).

## Behaviour

The set can be empty (for $u(y) = \lvert y \rvert$ on $\mathbb{R}$ at $0$), a single point (at a point of differentiability), or a larger convex set (for $u(y) = -\lvert y \rvert$ at $0$ it is $[-1, 1]$). It is local: it depends only on $u$ near $x$.

## Fidelity

Tran (2021), Definition 1.7, `chapter1-HJ.tex`, lines 392–399. The book's $D^+u(x)$ is defined by an upper limit $\le 0$ for $u$ on an open $\Omega \subset \mathbb{R}^n$. The Lean uses the equivalent $\varepsilon$-form of [[Frechet-Supergradient]] on a real inner product space with $u$ defined on the whole space; the equivalence is proved in [[Frechet-Differentials-Limsup-Characterization]]. There is no other difference.

Vacuity check: the set is a plain set-builder over a predicate with no derivative, integral, infimum, supremum or division, so no junk value arises. The examples above show that it is neither always empty nor always everything.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.frechetSuperdiff`, in `AnalysisBase.Spec.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.frechetSuperdiff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (u : E → ℝ) (x : E) : Set E
```

## Lean dependencies

None with notes.
<!-- generated:end -->
