---
type: "definition"
title: "Fréchet supergradient"
summary: "A vector p is a Fréchet supergradient of u at x if u(x+h) is at most u(x) + <p,h> plus any small multiple of |h| for all small h."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.IsSupergradient"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real inner product space, $u : E \to \mathbb{R}$ a function, and $x, p \in E$. The vector $p$ is a **Fréchet supergradient** of $u$ at $x$ if for every $\varepsilon > 0$ there is a neighbourhood $U$ of $0$ in $E$ such that
$$
u(x + h) \le u(x) + \langle p, h \rangle + \varepsilon \lVert h \rVert \qquad \text{for all } h \in U.
$$
The set of all such $p$ is the superdifferential, see [[Frechet-Superdifferential]]. The mirror notion is [[Frechet-Subgradient]]. It is equivalent to the form written with an upper limit; the Fidelity section says where that is proved.

## Why it matters

Supergradients are the generalized first derivatives that a function has at a concave kink. They let the viscosity inequalities for a Hamilton–Jacobi equation be tested on functions that are not differentiable, see [[Static-Viscosity-Subsolution]].

## Behaviour

The condition only involves the values of $u$ near $x$, and it makes no continuity assumption on $u$. If $u$ has a local maximum at $x$, then $p = 0$ is a supergradient. For $E = \mathbb{R}$ and $u(y) = -\lvert y \rvert$ at $x = 0$, every $p \in [-1, 1]$ is a supergradient, because $\langle p, h \rangle \ge -\lvert h \rvert$. For $u(y) = \lvert y \rvert$ at $x = 0$ there is none: the inequality at $h = \pm t$ would need $p \ge 1 - \varepsilon$ and $-p \ge 1 - \varepsilon$ for every $\varepsilon > 0$. If $E = \{0\}$ then every $p$ (only $p = 0$) is a supergradient.

## Fidelity

Tran (2021), Definition 1.7, `chapter1-HJ.tex`, lines 392–399. The book defines $D^+u(x)$ for $u$ defined on an open set $\Omega \subset \mathbb{R}^n$ as the set of $p$ with $\limsup_{y \to x} \frac{u(y) - u(x) - p \cdot (y - x)}{\lvert y - x \rvert} \le 0$. Differences:

- The Lean writes the condition with an explicit $\varepsilon > 0$ instead of an upper limit. [[Frechet-Differentials-Limsup-Characterization]] proves that this is equivalent to the upper limit taken in the extended reals over $y \to x$, $y \ne x$ (the book leaves $y \ne x$ implicit, since the quotient is undefined at $y = x$).
- The setting is a real inner product space $E$ with $u$ defined on all of $E$, not $\mathbb{R}^n$ with $u$ defined on an open set. The condition depends only on $u$ near $x$, so for $x$ in an open $\Omega$ and $u$ extended arbitrarily the notion is the same.

Vacuity check: the definition is satisfiable and not trivially true, as the examples above show (the set is empty for $\lvert y \rvert$ at $0$, and it is the closed unit interval for $-\lvert y \rvert$). No derivative, integral, infimum, supremum or division appears: the quotient of the book is replaced by a product, so no junk value can occur.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.IsSupergradient`, in `AnalysisBase.Spec.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.IsSupergradient.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (u : E → ℝ) (x p : E) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
