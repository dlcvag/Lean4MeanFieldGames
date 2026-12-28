---
type: "theorem"
title: "Subgradients at points of continuity"
summary: "A convex function continuous at an interior point has a continuous linear subgradient there."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.exists_subgradient_of_continuousAt"]
challenge: "Challenges.AnalysisBase.Convex.Duality"
task: "SUBGRADIENT-EXISTS"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $U \subseteq X$ be open and convex, and let $f : U \to \mathbb{R}$ be convex. If $f$ is continuous at $x \in U$, then there is a continuous linear functional $\varphi$ on $X$ with $f(x) + \varphi(y - x) \le f(y)$ for all $y \in U$.

## Why it matters

It's where the convex duality chain starts, and the stationary paper's infimal convolutions need subgradients.

## Proof idea

The interior of the epigraph over a neighbourhood of $x$ is a nonempty open convex set missing $(x, f(x))$; separate them with geometric Hahn–Banach, and check the separating functional isn't vertical.

## Fidelity

This is part of Brezis (2011), the remark after Proposition 1.10 on subdifferentials, and the standard result in convex analysis. The lecture notes registered as `ConvexDualityLecture` prove it too, as their interior-subgradient theorem; those notes were prepared with ChatGPT, so Brezis is the cited source. The convexity of $U$ is part of Mathlib's `ConvexOn`. Completeness isn't needed, because continuity at $x$ is assumed rather than derived from Baire's theorem.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Duality`

**Lean:** `AnalysisBase.Convex.exists_subgradient_of_continuousAt`, in `AnalysisBase.Convex.Duality`

```lean
AnalysisBase.Convex.exists_subgradient_of_continuousAt.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {U : Set X} {f : X → ℝ} (hU : IsOpen U) (hf : ConvexOn ℝ U f) {x : X}
  (hx : x ∈ U) (hcont : ContinuousAt f x) : ∃ φ, ∀ y ∈ U, f x + φ (y - x) ≤ f y
```

**Proof record:** [[Subgradient-At-Continuity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
