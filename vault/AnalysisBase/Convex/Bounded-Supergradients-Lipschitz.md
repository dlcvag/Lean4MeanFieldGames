---
type: "theorem"
title: "Bounded supergradients imply a Lipschitz bound"
summary: "A continuous function on Euclidean space whose Fréchet supergradients all have norm at most C is globally Lipschitz with constant C."
tags: ["analysis", "convex-analysis", "viscosity-solutions"]
aliases: []
lean: ["AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le"]
challenge: "Challenges.AnalysisBase.Convex.SupergradientLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $C_1 \ge 0$, and let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous on all of $\mathbb{R}^n$ (not assumed bounded). Assume that for every $x \in \mathbb{R}^n$ and every [[Frechet-Supergradient|Fréchet supergradient]] $p$ of $u$ at $x$ one has $\lVert p \rVert \le C_1$. Then $u$ is Lipschitz continuous with constant $C_1$ for the Euclidean distance:
$$
\lvert u(x) - u(y) \rvert \le C_1 \lVert x - y \rVert \qquad \text{for all } x, y \in \mathbb{R}^n.
$$

## Why it matters

It converts a bound on generalized gradients, which is what a viscosity argument produces, into a Lipschitz bound, without needing boundedness of $u$. It is used for a priori Lipschitz estimates of viscosity solutions.

## Proof idea

Argue by contradiction: if $u(x_0) - u(y_0) > (C_1 + \varepsilon)\lVert x_0 - y_0 \rVert$ for some $\varepsilon > 0$, maximize over a ball around $y_0$ the function $u(z) - u(y_0) - (C_1 + \varepsilon)\sqrt{\lVert z - y_0 \rVert^2 + \delta^2} - \eta (R^2 - \lVert z - y_0 \rVert^2)^{-1}$, with $R = \lVert x_0 - y_0 \rVert + 1$. For small $\delta, \eta > 0$ the maximum is attained at an interior point away from $y_0$, and there the smooth penalty touches $u$ from above, producing a supergradient of norm larger than $C_1$, a contradiction.

## Fidelity

Tran (2021), Lemma 1.33, `chapter1-HJ.tex`, lines 1638–1641 (left as Exercise 1.34, line 1657, with no proof in the book). Differences:

- The constant is a nonnegative real $C_1$ in the Lean. The book's $C_1$ is implicitly nonnegative: a negative $C_1$ could not satisfy the hypothesis, since supergradients exist (for $n = 0$ the only vector is $0$, and for $n \ge 1$ continuity gives some by [[Frechet-Differentials-Dense]]) and have norm $\ge 0$.
- The book says "at most $C_1$"; the Lean states `LipschitzWith` with exactly that constant.
- The Lean proof is the author's own, since the book gives none.

Vacuity check: the hypotheses are satisfiable, for instance $u(x) = \langle a, x \rangle$ with $\lVert a \rVert \le C_1$ (the only supergradient is $a$), or $u(x) = -\lvert x \rvert$. The hypothesis quantifies over all supergradients at all points, so it is not weakened by emptiness: where no supergradient exists it imposes nothing, and the conclusion still holds. The conclusion is a Lipschitz inequality with no derivative, integral, infimum, supremum or division, so no junk value can occur.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.SupergradientLipschitz`

**Lean:** `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le`, in `AnalysisBase.Convex.SupergradientLipschitz`

```lean
AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le {n : ℕ} {C₁ : NNReal}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
  (hbound :
    ∀ (x p : EuclideanSpace ℝ (Fin n)), AnalysisBase.Convex.IsSupergradient u x p → ‖p‖ ≤ ↑C₁) :
  LipschitzWith C₁ u
```

**Proof record:** [[Bounded-Supergradients-Lipschitz.proof]]

## Lean dependencies

- [[Frechet-Supergradient]]
<!-- generated:end -->
