---
type: "theorem"
title: "Properties of the quadratic sup-convolution"
summary: "For bounded u and eps > 0: -M <= u <= u^eps <= M, u^eps + |x|^2/(2 eps) is convex, and if u is upper semicontinuous, every supergradient p of u^eps at x has |p| <= 2 sqrt(M/eps) and is a supergradient of u at x + eps p. Also u_eps = -(-u)^eps for the totalized operations, for every u and eps, which is the book's identity for bounded u and eps > 0."
tags: ["analysis", "convexity", "sup-convolution"]
aliases: []
lean: ["AnalysisBase.Convex.quadraticSupConvolution_bounds", "AnalysisBase.Convex.convexOn_quadraticSupConvolution_add_sq", "AnalysisBase.Convex.quadraticSupConvolution_isSupergradient_norm_le_and_shift", "AnalysisBase.Convex.quadraticInfConvolution_eq_neg_quadraticSupConvolution"]
challenge: "Challenges.AnalysisBase.Convex.QuadraticSupConvolution"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $u : \mathbb{R}^n \to \mathbb{R}$, $\varepsilon > 0$ and $M \in \mathbb{R}$ with $|u(y)| \le M$ for every $y$, and let $u^\varepsilon$ be its [[Quadratic-Sup-Convolution]].

1. For every $x$, $-M \le u(x) \le u^\varepsilon(x) \le M$.
2. The function $x \mapsto u^\varepsilon(x) + |x|^2/(2\varepsilon)$ is convex on $\mathbb{R}^n$.
3. If moreover $u$ is upper semicontinuous and $p$ is a [[Frechet-Supergradient]] of $u^\varepsilon$ at $x$, then $|p| \le 2\sqrt{M/\varepsilon}$ and $p$ is a Fréchet supergradient of $u$ at $x + \varepsilon p$.

Moreover, for every $u : \mathbb{R}^n \to \mathbb{R}$, every $\varepsilon \in \mathbb{R}$ and every $x$, $u_\varepsilon(x) = -(-u)^\varepsilon(x)$, where $u_\varepsilon$ and $(-u)^\varepsilon$ are the totalized operations of [[Quadratic-Sup-Convolution]]: a supremum or infimum that does not exist in $\mathbb{R}$ is replaced by $0$, and the penalty is dropped at $\varepsilon = 0$. When $u$ is bounded and $\varepsilon > 0$ both sides are genuine (an infimum and minus a supremum), and this is the book's identity. Otherwise it may relate the fallback values only: for $n = 1$, $\varepsilon = 1$, $x = 0$ and $u(y) = -y^2$, the infimum of $-y^2 + y^2/2$ is $-\infty$ and the supremum of $y^2 - y^2/2$ is $+\infty$, and the identity reads $0 = -0$.

## Why it matters

These are the properties that make sup-convolution a regularization of subsolutions: $u^\varepsilon$ approximates $u$ from above, is semiconvex, and its superdifferential is controlled by that of $u$ at a nearby point, which gives [[Sup-Convolution-Of-Viscosity-Subsolution]]. The last identity transfers every property to inf-convolutions, for bounded $u$ and $\varepsilon > 0$.

## Proof idea

(1) Take $y = x$ for the lower bound and $u(y) \le M$ for the upper. (2) $u^\varepsilon(x) + |x|^2/(2\varepsilon)$ is the supremum over $y$ of $u(y) - |y|^2/(2\varepsilon) + x \cdot y/\varepsilon$, functions affine in $x$. (3) For upper semicontinuous bounded $u$ the supremum is attained at some $y$ with $|y - x|^2/(2\varepsilon) \le 2M$. If $p \in D^+u^\varepsilon(x)$, comparing $u^\varepsilon(x') \ge u(y + x' - x) - |y - x|^2/(2\varepsilon)$ near $x$ gives $p \in D^+u(y)$; and $u^\varepsilon(x') \ge u(y) - |y - x'|^2/(2\varepsilon)$, a smooth function touching $u^\varepsilon$ from below at $x$, gives $p = (y - x)/\varepsilon$, so $y = x + \varepsilon p$ and $|p| = |y - x|/\varepsilon \le 2\sqrt{M/\varepsilon}$.

## Fidelity

Tran (2021), Proposition F.2, `appendix-sup-convolution.tex`, lines 46–61 (label `prop: properties of sup-convolutions`), proof lines 66–109; the identity for $u_\varepsilon$ is stated after Definition F.1, lines 39–43.

Differences:

- Parts 1 and 2 do not need upper semicontinuity, which the book assumes for all three parts; the Lean assumes it only for part 3. They are stronger than the book's.
- The book takes $M > 0$ with $\|u\|_{L^\infty} \le M$; the Lean takes the bound at every point, which for a function defined everywhere is what $\|u\|_{L^\infty} \le M$ means in the book (it is not an almost-everywhere bound here, since $u^\varepsilon$ uses every value of $u$). $M \ge 0$ follows from the bound.
- $D^+$ is the Fréchet superdifferential of Definition 1.7, [[Frechet-Supergradient]], as in the book.
- The book states $u_\varepsilon = -(-u)^\varepsilon$ for bounded $u$ and $\varepsilon > 0$ (the setting of Definition F.1). The Lean identity has no hypothesis, because it is an identity of the totalized operations; for bounded $u$ and $\varepsilon > 0$ it is the book's, and otherwise it says nothing about convolutions in the book's sense (see the Statement).
- Convexity on $\mathbb{R}^n$ is Mathlib's `ConvexOn ℝ Set.univ`. The library also proves the semiconcavity form $-u^\varepsilon$ semiconcave with constant $1/\varepsilon$, which is not a target here.

Vacuity check: the hypotheses are satisfiable ($u = 0$, $M = 0$, any $\varepsilon > 0$; for part 3, $u$ continuous and bounded, such as $\sin$ of a coordinate). In parts 1–3 the supremum is over a set bounded above by $M$, so no fallback value of the supremum arises, and $\varepsilon > 0$, so no division by zero; the identity for $u_\varepsilon$ has neither guard, and the Statement says what it means then; the square root is of $M/\varepsilon \ge 0$. No integral appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.QuadraticSupConvolution`

**Lean:** `AnalysisBase.Convex.quadraticSupConvolution_bounds`, in `AnalysisBase.Convex.QuadraticSupConvolution`

```lean
AnalysisBase.Convex.quadraticSupConvolution_bounds {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ (y : EuclideanSpace ℝ (Fin n)), |u y| ≤ M)
  (x : EuclideanSpace ℝ (Fin n)) :
  -M ≤ u x ∧
    u x ≤ AnalysisBase.Convex.quadraticSupConvolution ε u x ∧
      AnalysisBase.Convex.quadraticSupConvolution ε u x ≤ M
```

**Proof record:** [[Quadratic-Sup-Convolution-Properties.proof]]

## Lean dependencies

- [[Frechet-Supergradient]]
- [[Quadratic-Sup-Convolution]]
<!-- generated:end -->
