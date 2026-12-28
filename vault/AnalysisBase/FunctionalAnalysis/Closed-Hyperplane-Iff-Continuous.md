---
type: "theorem"
title: "Closed hyperplanes correspond to continuous linear functionals"
summary: "An affine level set {x : f(x) = alpha} of a real linear functional on a real normed space is closed if and only if the functional is continuous."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isClosed_hyperplane_iff_continuous"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HahnBanachBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real normed vector space, let $f : E \to \mathbb{R}$ be a linear functional, and let $\alpha \in \mathbb{R}$. The level set
$$\{x \in E : f(x) = \alpha\}$$
is closed in $E$ if and only if $f$ is continuous.

## Why it matters

Geometric Hahn--Banach separation theorems separate convex sets by closed affine hyperplanes. Identifying closed level sets $\{f = \alpha\}$ with continuous linear functionals bridges geometric separation and continuous duality in normed spaces.

## Proof idea

If $f$ is continuous, $\{x \in E : f(x) = \alpha\} = f^{-1}(\{\alpha\})$ is closed as the preimage of a closed singleton. Conversely, if $f = 0$ then $f$ is continuous; if $f \neq 0$, choose $x_0 \in E$ with $f(x_0) = \alpha$, observe that $\ker f$ is a translate of $\{x \in E : f(x) = \alpha\}$ and hence closed, and conclude that $f$ is continuous from the closed-kernel criterion for linear functionals.

## Fidelity

Brezis (2011), Proposition 1.5, printed p. 5. Brezis defines an affine hyperplane $[f = \alpha]$ (printed p. 4) only when the linear functional $f$ does not vanish identically; the Lean declaration (`f : E →ₗ[ℝ] ℝ`) drops $f \neq 0$, since when $f = 0$ the level set is either $E$ (for $\alpha = 0$) or $\emptyset$ (for $\alpha \neq 0$), both closed, and the zero functional is continuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.isClosed_hyperplane_iff_continuous`, in `AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

```lean
AnalysisBase.FunctionalAnalysis.isClosed_hyperplane_iff_continuous.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E →ₗ[ℝ] ℝ) (α : ℝ) :
  IsClosed {x | f x = α} ↔ Continuous ⇑f
```

**Proof record:** [[Closed-Hyperplane-Iff-Continuous.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
