---
type: "definition"
title: "Fréchet subgradient"
summary: "A vector p is a Fréchet subgradient of u at x if u(x+h) is at least u(x) + <p,h> minus any small multiple of |h| for all small h."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.IsSubgradient"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real inner product space, $u : E \to \mathbb{R}$ a function, and $x, p \in E$. The vector $p$ is a **Fréchet subgradient** of $u$ at $x$ if for every $\varepsilon > 0$ there is a neighbourhood $U$ of $0$ in $E$ such that
$$
u(x) + \langle p, h \rangle - \varepsilon \lVert h \rVert \le u(x + h) \qquad \text{for all } h \in U.
$$
The set of all such $p$ is the subdifferential, see [[Frechet-Subdifferential]]. The mirror notion is [[Frechet-Supergradient]]: $p$ is a supergradient of $u$ at $x$ exactly when $-p$ is a subgradient of $-u$ at $x$. It is equivalent to the form written with a lower limit; the Fidelity section says where that is proved.

## Why it matters

Subgradients are the generalized first derivatives that a function has at a convex kink. They are used to test the supersolution inequality of a Hamilton–Jacobi equation on functions that are not differentiable, see [[Static-Viscosity-Supersolution]].

## Behaviour

The condition is local and makes no continuity assumption on $u$. If $u$ has a local minimum at $x$ then $p = 0$ is a subgradient. For $E = \mathbb{R}$ and $u(y) = \lvert y \rvert$ at $x = 0$, every $p \in [-1, 1]$ is a subgradient. For $u(y) = -\lvert y \rvert$ at $0$ there is none. This notion is local, and it is not the global subdifferential of convex analysis (the note [[Subdifferential]]), which asks for the inequality $u(y) \ge u(x) + \langle p, y - x \rangle$ for all $y$ and no error term.

## Fidelity

Tran (2021), Definition 1.7, `chapter1-HJ.tex`, lines 392–399. The book defines $D^-u(x)$ as the set of $p$ with $\liminf_{y \to x} \frac{u(y) - u(x) - p \cdot (y - x)}{\lvert y - x \rvert} \ge 0$. Differences:

- The Lean uses an explicit $\varepsilon > 0$ instead of the lower limit. [[Frechet-Differentials-Limsup-Characterization]] proves it equivalent to the lower limit in the extended reals over $y \to x$, $y \ne x$ (the book leaves $y \ne x$ implicit).
- The setting is a real inner product space $E$ with $u$ defined on all of $E$, rather than $\mathbb{R}^n$ with $u$ on an open set. Only the values of $u$ near $x$ matter.

Vacuity check: the definition is satisfiable and not trivially true, as the examples show. No derivative, integral, infimum, supremum or division appears in the statement, so no junk value can occur.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.IsSubgradient`, in `AnalysisBase.Spec.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.IsSubgradient.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (u : E → ℝ) (x p : E) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
