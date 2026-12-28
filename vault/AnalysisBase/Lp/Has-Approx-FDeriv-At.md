---
type: "definition"
title: "Approximate Fréchet derivative at a point"
summary: "A continuous linear map $L : \\mathbb{R}^n \\to \\mathbb{R}^m$ is an approximate derivative of $f$ at $x$ if the set where $\\Vert f(y) - f(x) - L(y - x) \\Vert > \\varepsilon \\Vert y - x \\Vert$ has Lebesgue density $0$ at $x$ for every $\\varepsilon > 0$."
tags: ["analysis", "measure-theory", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Lp.HasApproxFDerivAt"]
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$, let $f : \mathbb{R}^n \to \mathbb{R}^m$, let $L : \mathbb{R}^n \to \mathbb{R}^m$ be a continuous linear map, and let $x \in \mathbb{R}^n$. Then $L$ is an **approximate Fréchet derivative** of $f$ at $x$ if for every $\varepsilon > 0$,
$$
\lim_{r \to 0^+} \frac{\mathcal{L}^n\bigl(\overline{B}(x, r) \cap \{y \in \mathbb{R}^n : \varepsilon \Vert y - x \Vert < \Vert f(y) - f(x) - L(y - x) \Vert\}\bigr)}{\mathcal{L}^n(\overline{B}(x, r))} = 0.
$$

## Why it matters

Approximate differentiability is the natural differentiability notion for Sobolev and BV functions in geometric measure theory, where classical differentiability may fail on a dense set yet a linear first-order expansion holds outside a set of density zero.

## Proof idea

Direct definition on `EuclideanSpace ℝ (Fin n)` using closed balls `Metric.closedBall x r` and Lebesgue measure `volume`.

## Fidelity

This is Evans and Gariepy (2015), Definition 6.1 and equation ($\star$), printed p. 262. Writing $\varepsilon \Vert y - x \Vert < \Vert f(y) - f(x) - L(y - x) \Vert$ avoids division by zero at $y = x$ and works uniformly in all dimensions $n \in \mathbb{N}$ (including $n = 0$). Using a relational predicate `HasApproxFDerivAt f L x` rather than a total `ap Df` function avoids junk values where $f$ is not approximately differentiable.

Vacuity check: satisfied by every Fréchet-differentiable function at $x$ (`HasFDerivAt.hasApproxFDerivAt`), and `𝓝[>] (0 : ℝ)` is `NeBot` with positive finite ball measure $\mathcal{L}^n(\overline{B}(x, r))$ for all $r > 0$.

## References

- [@evansgariepy2015, Definition 6.1, p. 262] variant: Lean states the unfolded condition on `eps * |y - x| < |f y - f x - L (y - x)|` with closed balls, as in the book's display (⋆) in the proof of Theorem 6.3, instead of the quotient inside an approximate limit; this avoids division by 0 at `y = x`, and `L` is a continuous linear map, a relation rather than the book's notation `ap Df`. Anchor: "approximately differentiable at".

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Lp.HasApproxFDerivAt`, in `AnalysisBase.Spec.Lp.Approximate`

```lean
AnalysisBase.Lp.HasApproxFDerivAt {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
