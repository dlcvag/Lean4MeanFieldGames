---
type: "theorem"
title: "Superdifferential of a function as the negative of the subdifferential of its negative"
summary: "D⁺u(x) equals the set of -p over all p in D⁻(-u)(x)."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.frechetSuperdiff_eq_neg_frechetSubdiff_neg"]
challenge: "Challenges.AnalysisBase.Convex.FrechetDifferentials"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real inner product space, $u : E \to \mathbb{R}$ any function and $x \in E$. Then
$$
D^+u(x) = -D^-(-u)(x) = \{ -p : p \in D^-(-u)(x) \},
$$
where $D^+$ is the [[Frechet-Superdifferential]] and $D^-$ the [[Frechet-Subdifferential]]. Equivalently, $p$ is a supergradient of $u$ at $x$ if and only if $-p$ is a subgradient of $-u$ at $x$.

## Why it matters

It reduces every statement about subdifferentials to one about superdifferentials, so the supersolution case of a viscosity statement follows from the subsolution case applied to $-u$.

## Proof idea

The proof is at the level of the predicates: the $\varepsilon$-inequality for $p$ and $u$ becomes the $\varepsilon$-inequality for $-p$ and $-u$ after negating both sides and using $\langle -p, h \rangle = -\langle p, h \rangle$. The set equality then follows by extensionality.

## Fidelity

Tran (2021), Proposition 1.10(a), `chapter1-HJ.tex`, lines 491–495 (the book calls the proof obvious). Differences:

- The Lean setting is a real inner product space $E$, which need not be complete (completeness enters the challenge file only later, for the statements with the gradient), not $\mathbb{R}^n$, and $u$ is defined on all of $E$ rather than on an open set. The differentials depend only on the values near $x$, so nothing is lost.
- Neither the book nor the Lean assumes continuity of $u$.

Vacuity check: the statement is an unconditional equality of sets, valid for every $u$ and $x$ (when one side is empty so is the other). The set negation $-S$ is the elementwise negation. No derivative, integral, infimum, supremum or division appears, so no junk value can occur.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.FrechetDifferentials`

**Lean:** `AnalysisBase.Convex.frechetSuperdiff_eq_neg_frechetSubdiff_neg`, in `AnalysisBase.Convex.FrechetDifferentials`

```lean
AnalysisBase.Convex.frechetSuperdiff_eq_neg_frechetSubdiff_neg.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E → ℝ) (x : E) :
  AnalysisBase.Convex.frechetSuperdiff u x = -AnalysisBase.Convex.frechetSubdiff (fun y => -u y) x
```

**Proof record:** [[Frechet-Superdifferential-Negation.proof]]

## Lean dependencies

- [[Frechet-Subdifferential]]
- [[Frechet-Superdifferential]]
<!-- generated:end -->
