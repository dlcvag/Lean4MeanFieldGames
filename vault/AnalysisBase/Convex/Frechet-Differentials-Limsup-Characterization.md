---
type: "theorem"
title: "Upper and lower limit form of the Fréchet differentials"
summary: "A vector is a Fréchet supergradient exactly when the upper limit of the first-order remainder quotient is at most 0 in the extended reals, and a subgradient exactly when the lower limit is at least 0."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.isSupergradient_iff_limsup_ereal_le_zero", "AnalysisBase.Convex.isSubgradient_iff_zero_le_liminf_ereal"]
challenge: "Challenges.AnalysisBase.Convex.FrechetDifferentials"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real inner product space, $u : E \to \mathbb{R}$ any function, and $x, p \in E$. For $y \ne x$ put
$$
q(y) = \frac{u(y) - u(x) - \langle p, y - x \rangle}{\lVert y - x \rVert} \in \mathbb{R} \subset [-\infty, +\infty].
$$
1. $p$ is a [[Frechet-Supergradient|Fréchet supergradient]] of $u$ at $x$ if and only if $\limsup_{y \to x,\, y \ne x} q(y) \le 0$, the upper limit being taken in the extended reals $[-\infty, +\infty]$.
2. $p$ is a [[Frechet-Subgradient|Fréchet subgradient]] of $u$ at $x$ if and only if $\liminf_{y \to x,\, y \ne x} q(y) \ge 0$, in the extended reals.

## Why it matters

The project defines supergradients and subgradients with an explicit $\varepsilon > 0$, which avoids real-valued limits that would take a junk value when $q$ is unbounded. This theorem shows that the definitions agree with the limit form used in the book, so the notes [[Frechet-Superdifferential]] and [[Frechet-Subdifferential]] are faithful.

## Proof idea

Substitute $h = y - x$ and divide by $\lVert y - x \rVert > 0$. If $p$ is a supergradient, then for each $\varepsilon > 0$ the quotient is eventually at most $\varepsilon$ on the punctured neighbourhood, so the upper limit is at most every $\varepsilon > 0$, hence at most $0$ (the cases $-\infty$ and $+\infty$ of the extended value are handled separately). Conversely, an upper limit at most $0$ is strictly below each $\varepsilon > 0$, so eventually the quotient is below $\varepsilon$, and multiplying back gives the $\varepsilon$-inequality; at $h = 0$ it holds as an equality. The lower limit case is the same with the inequalities reversed.

## Fidelity

Tran (2021), Definition 1.7, `chapter1-HJ.tex`, lines 392–399. The book writes $\limsup_{y \to x}$ and $\liminf_{y \to x}$ of the quotient, with $u$ on an open set $\Omega \subset \mathbb{R}^n$. Differences:

- The limit is taken over $y \to x$ with $y \ne x$, which the book leaves implicit because the quotient is undefined at $y = x$.
- The limit is taken in the extended reals, so an unbounded quotient gives $+\infty$ for the upper limit (and the condition fails) rather than a real value. This is how the book's definition has to be read.
- The setting is a real inner product space and $u$ is defined on the whole space.

Vacuity check: the statement has no hypotheses beyond the data, and no junk value occurs. The division is by $\lVert y - x \rVert$, which is nonzero for every $y \ne x$, the only points that matter on the punctured filter. Limits are in the extended reals, where they are always defined. In the degenerate case $E = \{0\}$ the punctured filter is empty, the upper limit is $-\infty$ and the lower limit is $+\infty$, so both sides of both equivalences are true, consistent with the $\varepsilon$-definition (which holds for the only vector). Examples where the left side holds and fails exist, e.g. $u = -\lvert y \rvert$ and $u = \lvert y \rvert$ at $0$ on $\mathbb{R}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.FrechetDifferentials`

**Lean:** `AnalysisBase.Convex.isSupergradient_iff_limsup_ereal_le_zero`, in `AnalysisBase.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.isSupergradient_iff_limsup_ereal_le_zero.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E → ℝ) (x p : E) :
  AnalysisBase.Convex.IsSupergradient u x p ↔
    Filter.limsup (fun y => ↑((u y - u x - inner ℝ p (y - x)) / ‖y - x‖)) (nhdsWithin x {x}ᶜ) ≤ 0
```

**Proof record:** [[Frechet-Differentials-Limsup-Characterization.proof]]

## Lean dependencies

- [[Frechet-Subgradient]]
- [[Frechet-Supergradient]]
<!-- generated:end -->
