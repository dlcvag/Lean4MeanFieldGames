---
type: "definition"
title: "Approximate limit"
summary: "A point l is the approximate limit of f at x if, for every ε > 0, the set where |f − l| ≥ ε has Lebesgue density zero at x."
tags: ["analysis", "lp-spaces", "measure-theory"]
aliases: []
lean: ["AnalysisBase.Lp.HasApproxLimit"]
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n, m \ge 0$ be integers, equip $\mathbb{R}^n$ and $\mathbb{R}^m$ with their Euclidean norms, and let $\mathcal{L}^n$ be Lebesgue measure on $\mathbb{R}^n$. Let $f : \mathbb{R}^n \to \mathbb{R}^m$, $x \in \mathbb{R}^n$ and $l \in \mathbb{R}^m$. Then $l$ is the **approximate limit** of $f$ at $x$ if for every $\varepsilon > 0$
$$
\lim_{r \to 0^+} \frac{\mathcal{L}^n\bigl(B(x, r) \cap \{ y : \lvert f(y) - l \rvert \ge \varepsilon \}\bigr)}{\mathcal{L}^n(B(x, r))} = 0,
$$
where $B(x, r)$ is the closed ball of radius $r$ about $x$ and $\mathcal{L}^n$ of a set that need not be measurable is its outer measure.

## Why it matters

Approximate limits are the measure-theoretic replacement for pointwise limits. They define [[Approx-Continuous-At|approximate continuity]], and the approximate derivative is an approximate limit of difference quotients ([[Has-Approx-FDeriv-At-Iff-Has-Approx-Limit]]).

## Proof idea

This is a definition.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), Definition 1.27, printed p. 56.

No measurability of $f$ is assumed, as in the book: Mathlib's measure of an arbitrary set is its outer measure. The quotient is taken in $[0, \infty]$; for $r > 0$ the closed ball has positive finite measure, so the quotient is an ordinary ratio there, and only $r > 0$ matters in the limit. The definition was moved unchanged from `AnalysisBase.Lp.ApproximateLimits` to `AnalysisBase.Spec.Lp.Approximate` on 23 November 2026.

## References

- [@evansgariepy2015, Definition 1.27, p. 56] exact: same definition, with closed balls, no measurability of `f` assumed, and the measure of a non-measurable set read as outer measure. Anchor: "approximate limit of f as".

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Lp.HasApproxLimit`, in `AnalysisBase.Spec.Lp.Approximate`

```lean
AnalysisBase.Lp.HasApproxLimit {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (x : EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin m)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
