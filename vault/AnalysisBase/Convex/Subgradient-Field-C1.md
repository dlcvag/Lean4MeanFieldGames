---
type: "theorem"
title: "A function with a continuous subgradient field is C1"
summary: "A function with a continuous field of subgradients is continuously differentiable."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.contDiff_of_continuous_subgradient"]
challenge: "Challenges.AnalysisBase.Convex.Subgradient"
task: "SUBGRADIENT-C1"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real inner product space, let $f : E \to \mathbb{R}$, and let $g : E \to E$ be continuous with $f(x) + \langle g(x), y - x \rangle \le f(y)$ for all $x, y \in E$. Then $f$ is continuously differentiable.

## Why it matters

It's the form applications use.

## Proof idea

[[Subgradient-Field-Gradient]], together with continuity of the map from a vector to its inner product functional.

## Fidelity

A direct corollary. Lean's `ContDiff ℝ 1` is the usual meaning.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Subgradient`

**Lean:** `AnalysisBase.Convex.contDiff_of_continuous_subgradient`, in `AnalysisBase.Convex.Subgradient`

```lean
AnalysisBase.Convex.contDiff_of_continuous_subgradient.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
  (hsub : ∀ (x y : E), f x + inner ℝ (g x) (y - x) ≤ f y) : ContDiff ℝ 1 f
```

**Proof record:** [[Subgradient-Field-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
