---
type: "theorem"
title: "Uniqueness of the approximate Fréchet derivative"
summary: "If a function $f : \\mathbb{R}^n \\to \\mathbb{R}^m$ has two approximate Fréchet derivatives $L$ and $L'$ at $x$, then $L = L'$."
tags: ["analysis", "measure-theory", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Lp.HasApproxFDerivAt.unique"]
challenge: "Challenges.AnalysisBase.Lp.ApproximateDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$, let $f : \mathbb{R}^n \to \mathbb{R}^m$, let $x \in \mathbb{R}^n$, and let $L, L' : \mathbb{R}^n \to \mathbb{R}^m$ be continuous linear maps. If both $L$ and $L'$ are [[Has-Approx-FDeriv-At|approximate Fréchet derivatives]] of $f$ at $x$, then $L = L'$.

## Why it matters

Uniqueness ensures that the approximate derivative of a function at a point is well-defined whenever it exists, without any measurability hypothesis on $f$.

## Proof idea

Suppose $L \neq L'$, so there exists a unit vector $v$ with $\Vert (L - L') v \Vert > 0$. By continuity of $L - L'$, there is a cone/sector around $v$ of positive fractional Lebesgue measure inside every ball $\overline{B}(x, r)$ on which $\Vert (L - L')(y - x) \Vert \ge 2 \varepsilon \Vert y - x \Vert$. On the other hand, by the triangle inequality, every point in that sector violates the approximate-derivative bound for either $L$ or $L'$ at level $\varepsilon$, contradicting that the union of both bad sets has density $0$ at $x$.

## Fidelity

This is Evans and Gariepy (2015), Theorem 6.3 (first assertion), printed pp. 262–263, for arbitrary $f : \mathbb{R}^n \to \mathbb{R}^m$ and all $n, m \in \mathbb{N}$. The challenge `Challenges.AnalysisBase.Lp.ApproximateDifferentiability` states the target independently.

Vacuity check: satisfied by any differentiable function; holds unconditionally for all $n, m \in \mathbb{N}$ (including $n = 0$, where all linear maps $\mathbb{R}^0 \to \mathbb{R}^m$ are equal).

## References

- [@evansgariepy2015, Theorem 6.3, pp. 262-263] exact: first assertion, uniqueness of the approximate derivative, for arbitrary `f`; the proof is on p. 263. Anchor: "An approximate derivative is unique".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ApproximateDifferentiability`

**Lean:** `AnalysisBase.Lp.HasApproxFDerivAt.unique`, in `AnalysisBase.Lp.ApproximateDifferentiability`

```lean
AnalysisBase.Lp.HasApproxFDerivAt.unique {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {L L' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
  (h : AnalysisBase.Lp.HasApproxFDerivAt f L x) (h' : AnalysisBase.Lp.HasApproxFDerivAt f L' x) :
  L = L'
```

**Proof record:** [[Approx-FDeriv-Unique.proof]]

## Lean dependencies

- [[Has-Approx-FDeriv-At]]
<!-- generated:end -->
