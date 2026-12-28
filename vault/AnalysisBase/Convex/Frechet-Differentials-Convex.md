---
type: "theorem"
title: "Convexity of the Fréchet superdifferential and subdifferential"
summary: "For every function u and point x, the sets D⁺u(x) and D⁻u(x) are convex, possibly empty."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.convex_frechetSuperdiff", "AnalysisBase.Convex.convex_frechetSubdiff"]
challenge: "Challenges.AnalysisBase.Convex.FrechetDifferentials"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real inner product space, $u : E \to \mathbb{R}$ any function and $x \in E$.
1. The [[Frechet-Superdifferential]] $D^+u(x)$ is a convex subset of $E$.
2. The [[Frechet-Subdifferential]] $D^-u(x)$ is a convex subset of $E$.

Either set may be empty, in which case convexity is trivial.

## Why it matters

Convexity makes the one-sided differentials behave like generalized gradients at kinks: at a concave corner $D^+u(x)$ is a convex set of slopes, as in $D^+(-\lvert y \rvert)(0) = [-1, 1]$.

## Proof idea

Given $p, q$ in the set and weights $a, b \ge 0$ with $a + b = 1$, take the neighbourhoods on which the $\varepsilon$-inequality holds for $p$ and for $q$; on their intersection, multiply the two inequalities by $a$ and $b$, add, and use linearity of the inner product and $a + b = 1$ to get the inequality for $ap + bq$.

## Fidelity

Tran (2021), Proposition 1.10(b), `chapter1-HJ.tex`, lines 491–496 (called obvious in the proof). Differences:

- The Lean is on a real inner product space $E$, which need not be complete, with $u$ defined everywhere, not on an open subset of $\mathbb{R}^n$. The differentials depend only on the values of $u$ near $x$, so no case of the source is lost, and the proof uses no property of $\mathbb{R}^n$ beyond the inner product.
- The conclusion is split into two declarations, one for each differential.

Vacuity check: the statement is unconditional. It is not vacuous in the sense that the sets are nonempty for suitable $u$ (singleton at a point of differentiability, $[-1, 1]$ for $-\lvert y \rvert$ at $0$ in $\mathbb{R}$), but it also holds, with no content, when the set is empty. No derivative, integral, infimum, supremum or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.FrechetDifferentials`

**Lean:** `AnalysisBase.Convex.convex_frechetSuperdiff`, in `AnalysisBase.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.convex_frechetSuperdiff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (u : E → ℝ) (x : E) : Convex ℝ (AnalysisBase.Convex.frechetSuperdiff u x)
```

**Proof record:** [[Frechet-Differentials-Convex.proof]]

## Lean dependencies

- [[Frechet-Subdifferential]]
- [[Frechet-Superdifferential]]
<!-- generated:end -->
