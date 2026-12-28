---
type: "definition"
title: "Approximate continuity at a point"
summary: "A map between Euclidean spaces is approximately continuous at a point if its approximate limit there equals its value."
tags: ["analysis", "lp-spaces", "measure-theory"]
aliases: []
lean: ["AnalysisBase.Lp.ApproxContinuousAt"]
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \ge 0$ be integers, let $f : \mathbb{R}^n \to \mathbb{R}^m$, and let $x \in \mathbb{R}^n$.
The map $f$ is approximately continuous at $x$ if $f(x)$ is the approximate limit of $f$ at $x$, meaning that for every $\varepsilon > 0$,
$$
\lim_{r \to 0^+} \frac{\mathcal{L}^n(\overline{B}(x, r) \cap \{ y \in \mathbb{R}^n : \lVert f(y) - f(x) \rVert \ge \varepsilon \})}{\mathcal{L}^n(\overline{B}(x, r))} = 0,
$$
where $\overline{B}(x, r)$ is the closed Euclidean ball of center $x$ and radius $r$ and $\mathcal{L}^n$ is $n$-dimensional Lebesgue outer measure.

## Why it matters

Every Lebesgue-measurable function between Euclidean spaces is approximately continuous almost everywhere (Evans–Gariepy, Theorem 1.37), providing a measure-theoretic substitute for continuity that is invariant on sets of density one and underlies approximate differentiability.

## Proof idea

This is a definition specializing `AnalysisBase.Lp.HasApproxLimit f x l` to $l = f(x)$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §1.7.2, Definition 1.29, printed p. 58.

Lean defines `ApproxContinuousAt f x` as `HasApproxLimit f x (f x)`, where [[Has-Approx-Limit]] formalizes the approximate limit of Definition 1.27, printed p. 56. That definition uses the ratio $\mathcal{L}^n(B(x,r) \cap \{|f - l| \ge \varepsilon\}) / \mathcal{L}^n(B(x,r))$, and Lean uses `volume (closedBall x r)` in the denominator and the non-strict inequality `ε ≤ ‖f y - f x‖` in the numerator, so the two agree; whether the ball is taken open or closed changes nothing, since its boundary sphere is null. Along `𝓝[>] 0`, `volume (closedBall x r)` is strictly positive and finite, so the `ENNReal` division is never degenerate. An earlier version of this note cited Definition 1.28 with an $r^n$ denominator; Definition 1.28 is the approximate lim sup and lim inf, and the citation was corrected on 29 November 2026.

## References

- [@evansgariepy2015, Definition 1.29, p. 58] exact: same definition; Lean takes `HasApproxLimit f x (f x)` with closed balls and the non-strict inequality, as in Definition 1.27. Anchor: "approximately continuous at".

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Lp.ApproxContinuousAt`, in `AnalysisBase.Spec.Lp.Approximate`

```lean
AnalysisBase.Lp.ApproxContinuousAt {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
