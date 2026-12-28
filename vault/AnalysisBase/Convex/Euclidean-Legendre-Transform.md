---
type: "definition"
title: "Legendre transform on R^n, and a matrix acting on R^n"
summary: "The Legendre transform of an extended-real function on R^n, phi*(x) = sup_y (x.y - phi(y)), and the action of an n by n real matrix on R^n."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.euclideanLegendre", "AnalysisBase.Convex.matMulVec"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $\phi : \mathbb{R}^n \to [-\infty, +\infty]$, its **Legendre transform** is
$$
\phi^*(x) = \sup_{y \in \mathbb{R}^n} \bigl( x \cdot y - \phi(y) \bigr) \qquad (x \in \mathbb{R}^n),
$$
the [[Fenchel-Conjugate]] of $\phi$ evaluated at the functional $y \mapsto x \cdot y$. For a real $n \times n$ matrix $B$, the map $x \mapsto Bx$ is the usual product of $B$ with the column of coordinates of $x$.

## Why it matters

These are the operations in the conclusion of Theorem C.1, $(T\phi)(x) = \phi^*(Bx + v_0) + v_0 \cdot x + c_0$ ([[Legendre-Transform-Characterization]]).

## Behaviour

The supremum is taken in $[-\infty, +\infty]$, with the convention of the conjugate for $x \cdot y - \phi(y)$ when $\phi(y) = \pm\infty$, so $\phi^*$ is always defined. The transform of the constant $+\infty$ is $-\infty$, and that of the constant $-\infty$ is $+\infty$. On [[Legendre-Characterization-Class]] it is an order-reversing involution.

## Fidelity

Tran (2021), Appendix C, `appendix-L-characterization.tex`, lines 22–26. Moved unchanged into `AnalysisBase.Spec.Convex.LegendreCharacterization` on 11 December 2026 (`docs/SPEC_CHANGES.md`). `euclideanLegendre φ x` is `conjugate φ (InnerProductSpace.toDual ℝ _ x)`, and `matMulVec B x` transports `B.mulVec` through `EuclideanSpace.equiv`. Subtraction in `EReal` follows Mathlib: $a - (+\infty) = -\infty$ for finite or $-\infty$ $a$, which is the book's value of $x \cdot y - \phi(y)$ at a point where $\phi(y) = +\infty$.

Vacuity check: the supremum is in a complete lattice and always defined; no derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.euclideanLegendre`, in `AnalysisBase.Spec.Convex.LegendreCharacterization`

```lean
AnalysisBase.Convex.euclideanLegendre {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EReal)
  (x : EuclideanSpace ℝ (Fin n)) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
