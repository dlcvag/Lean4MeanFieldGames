---
type: "theorem"
title: "A continuous field of subgradients is a gradient"
summary: "If a continuous map gives a subgradient of a function at every point, then the function is differentiable with that gradient."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient"]
challenge: "Challenges.AnalysisBase.Convex.Subgradient"
task: "SUBGRADIENT-GRADIENT"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real inner product space, let $f : E \to \mathbb{R}$, and let $g : E \to E$ be continuous with $f(x) + \langle g(x), y - x \rangle \le f(y)$ for all $x, y \in E$. Then $f$ is Fréchet differentiable at every $x$, with $Df(x) = \langle g(x), \cdot \rangle$.

## Why it matters

It's the envelope-theorem step used for infimal convolutions in the weak-growth case of the stationary paper.

## Proof idea

At $x$, the two subgradient inequalities give $0 \le f(y) - f(x) - \langle g(x), y - x \rangle \le \langle g(y) - g(x), y - x \rangle$, which is $o(\Vert y - x \Vert)$ by continuity of $g$.

## Fidelity

The sibling states this on `Fin d → ℝ` with a coordinate pairing. Here it's on any real inner product space, since the proof uses nothing more, and completeness isn't needed. Convexity of $f$ isn't assumed, because the hypothesis implies it. The source paper's use is in Section 5, as `eq:inf-conv.diff-relation1`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Subgradient`

**Lean:** `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`, in `AnalysisBase.Convex.Subgradient`

```lean
AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
  (hsub : ∀ (x y : E), f x + inner ℝ (g x) (y - x) ≤ f y) (x : E) :
  HasFDerivAt f ((innerSL ℝ) (g x)) x
```

**Proof record:** [[Subgradient-Field-Gradient.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
