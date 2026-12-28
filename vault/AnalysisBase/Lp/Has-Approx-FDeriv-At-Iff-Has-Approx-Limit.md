---
type: "theorem"
title: "Approximate Fréchet derivative as an approximate limit of the difference quotient"
summary: "A linear map $L$ is an approximate Fréchet derivative of $f$ at $x$ if and only if the punctured difference quotient $\\Vert y - x \\Vert^{-1}(f(y) - f(x) - L(y - x))$ has approximate limit $0$ at $x$."
tags: ["analysis", "measure-theory", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit"]
challenge: "Challenges.AnalysisBase.Lp.ApproximateDifferentiability"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \in \mathbb{N}$, let $f : \mathbb{R}^n \to \mathbb{R}^m$, let $L : \mathbb{R}^n \to \mathbb{R}^m$ be a continuous linear map, and let $x \in \mathbb{R}^n$. Then $L$ is an [[Has-Approx-FDeriv-At|approximate Fréchet derivative]] of $f$ at $x$ if and only if the punctured difference quotient
$$
g(y) = \begin{cases} 0 & \text{if } y = x, \\ \Vert y - x \Vert^{-1} \bigl(f(y) - f(x) - L(y - x)\bigr) & \text{if } y \neq x \end{cases}
$$
has [[Has-Approx-Limit|approximate limit]] $0$ at $x$.

## Why it matters

Certifies that the division-free definition `HasApproxFDerivAt` is completely equivalent to Evans and Gariepy's approximate-limit formulation of approximate differentiability.

## Proof idea

For $y \neq x$, $\Vert g(y) \Vert = \Vert f(y) - f(x) - L(y - x) \Vert / \Vert y - x \Vert$, while $g(x) = 0$ excludes $y = x$ from $\{y : \varepsilon \le \Vert g(y) \Vert\}$ for every $\varepsilon > 0$. Quantifying over all $\varepsilon > 0$ makes the strict inequality in `HasApproxFDerivAt` and the non-strict inequality in `HasApproxLimit` equivalent.

## Fidelity

Establishes equivalence between the two formulations in Evans and Gariepy (2015), Definition 6.1 and equation ($\star$), printed p. 262. The challenge `Challenges.AnalysisBase.Lp.ApproximateDifferentiability` states the target independently. Note that `AnalysisBase.Lp.HasApproxLimit` does not yet have a vault note to link to.

Vacuity check: the piecewise definition at $y = x$ avoids $0 / 0$, and the equivalence holds in all dimensions $n, m \in \mathbb{N}$ (including $n = 0$).

## References

- [@evansgariepy2015, Definition 6.1, p. 262] variant: not a printed statement; it shows that the book's definition (approximate limit of the difference quotient is 0) agrees with the formulation `HasApproxFDerivAt`, with the quotient set to 0 at `y = x` and `L` a continuous linear map. Anchor: "approximately differentiable at".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ApproximateDifferentiability`

**Lean:** `AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit`, in `AnalysisBase.Lp.ApproximateDifferentiability`

```lean
AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
  AnalysisBase.Lp.HasApproxFDerivAt f L x ↔
    AnalysisBase.Lp.HasApproxLimit
      (fun y => if y = x then 0 else ‖y - x‖⁻¹ • (f y - f x - L (y - x))) x 0
```

**Proof record:** [[Has-Approx-FDeriv-At-Iff-Has-Approx-Limit.proof]]

## Lean dependencies

- [[Has-Approx-FDeriv-At]]
- [[Has-Approx-Limit]]
<!-- generated:end -->
