---
type: "theorem"
title: "Both Fréchet differentials are nonempty exactly at points of differentiability"
summary: "D⁺u(x) and D⁻u(x) are both nonempty iff u is differentiable at x, and then both equal the singleton of the gradient."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt", "AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient"]
challenge: "Challenges.AnalysisBase.Convex.FrechetDifferentials"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a complete real inner product space (so that the gradient is defined), $u : E \to \mathbb{R}$ an arbitrary function, and $x \in E$.
1. The sets $D^+u(x)$ ([[Frechet-Superdifferential]]) and $D^-u(x)$ ([[Frechet-Subdifferential]]) are both nonempty if and only if $u$ is Fréchet differentiable at $x$.
2. If $u$ is differentiable at $x$, then $D^+u(x) = D^-u(x) = \{\nabla u(x)\}$, where $\nabla u(x)$ is the gradient of $u$ at $x$.

No continuity of $u$ elsewhere is assumed.

## Why it matters

It says that the viscosity definition is consistent with classical calculus: at a point where $u$ is differentiable, the differentials contain only the gradient, so the viscosity inequality reduces to the classical one ([[Static-Viscosity-Solution-Consistency]]).

## Proof idea

If $p \in D^+u(x)$ and $q \in D^-u(x)$, then for every $\varepsilon > 0$ the two $\varepsilon$-inequalities (with $\varepsilon / 2$) give $\langle q - p, h \rangle \le \varepsilon \lVert h \rVert$ for small $h$; testing along $h = t(q - p)$ forces $q = p$. Then $\lvert u(x+h) - u(x) - \langle p, h \rangle \rvert \le \varepsilon \lVert h \rVert$ for small $h$, which is differentiability with gradient $p$. Conversely at a differentiable point the little-$o$ bound gives $\nabla u(x)$ in both sets, and the argument above (applied to $-u$ for the subdifferential) shows no other vector belongs.

## Fidelity

Tran (2021), Proposition 1.10(c), `chapter1-HJ.tex`, lines 497–498, proof lines 514–537. Differences:

- The book's proof goes through Theorem 1.8 (touching by $C^1$ functions), which needs $u$ continuous. The book's statement has no continuity assumption, and the Lean proves the statement as printed with a direct $\varepsilon$ argument, with no extra hypothesis. This is as the Lean docstring says.
- The Lean setting is a real Hilbert space with $u$ defined everywhere, not an open subset of $\mathbb{R}^n$.
- The conclusion is split into two declarations (the equivalence, and the singleton formula). The book's $Df(x)$ is the gradient.

Vacuity check: the statement is unconditional, and no junk value occurs in either part. The gradient $\nabla u(x)$ appears only in part 2, whose hypothesis is differentiability at $x$, so the gradient is the genuine one there (it would be $0$ at a non-differentiable point). A nonvacuous instance is $u(y) = \lVert y \rVert^2$ at any $x$, with both sets equal to $\{2x\}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.FrechetDifferentials`

**Lean:** `AnalysisBase.Convex.frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt`, in `AnalysisBase.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt.{u_1}
  {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → ℝ)
  (x : E) :
  (AnalysisBase.Convex.frechetSuperdiff u x).Nonempty ∧
      (AnalysisBase.Convex.frechetSubdiff u x).Nonempty ↔
    DifferentiableAt ℝ u x
```

**Proof record:** [[Frechet-Differentials-Differentiability.proof]]

## Lean dependencies

- [[Frechet-Subdifferential]]
- [[Frechet-Superdifferential]]
<!-- generated:end -->
