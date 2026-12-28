---
type: "definition"
title: "Delta-type and affine functions"
summary: "The function equal to c at z and plus infinity elsewhere, and the affine function x mapsto a.x + s, both with values in the extended reals."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.deltaFn", "AnalysisBase.Convex.affineFn"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $z, a \in \mathbb{R}^n$ and $c, s \in \mathbb{R}$, the **delta-type function** $D_z + c$ and the **affine function** $l_a + s$ are the functions $\mathbb{R}^n \to [-\infty, +\infty]$ given by
$$
(D_z + c)(x) = \begin{cases} c, & x = z,\\ +\infty, & x \ne z, \end{cases} \qquad (l_a + s)(x) = a \cdot x + s.
$$

## Why it matters

An order-reversing involution exchanges the two kinds ([[Order-Reversing-Involution-Delta-Affine]]), and every member of the class is a convex envelope of an infimum of delta-type functions, so knowing $T$ on them determines $T$ ([[Legendre-Characterization-From-Delta-Representation]]).

## Behaviour

Both kinds are in [[Legendre-Characterization-Class]]. The Legendre transform of $D_z + c$ is $l_z - c$, and that of $l_a + s$ is $D_a - s$. Distinct parameters give distinct functions.

## Fidelity

Tran (2021), Appendix C, `appendix-L-characterization.tex`, lines 90–98 ($D_z$) and lines 238–252 ($l_a$, written $l_a(x) = a \cdot x$). Moved unchanged into `AnalysisBase.Spec.Convex.LegendreCharacterization` on 11 December 2026 (`docs/SPEC_CHANGES.md`). The Lean takes $z, a$ in `EuclideanSpace ℝ (Fin n)` and the dot product as `inner`, and casts the real values into `EReal`. Remark C.7 writes the affine family with two letters, $s$ and $c$, for one parameter (misprint 19); the Lean uses one.

Vacuity check: both are total functions with no case of junk; no derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.deltaFn`, in `AnalysisBase.Spec.Convex.LegendreCharacterization`

```lean
AnalysisBase.Convex.deltaFn {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
  EuclideanSpace ℝ (Fin n) → EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
