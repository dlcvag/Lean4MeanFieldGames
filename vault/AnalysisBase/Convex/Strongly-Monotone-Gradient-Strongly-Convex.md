---
type: "theorem"
title: "A strongly monotone gradient gives strong convexity"
summary: "If the derivative of f is c-strongly monotone then f is c-strongly convex in the sense of Mathlib."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv", "AnalysisBase.Convex.strongConvexOn_of_strongMonotone_gradient"]
challenge: "Challenges.AnalysisBase.Convex.GradientQuadraticBounds"
task: "CONVEX-GRADIENT-QUADRATIC-BOUNDS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $G$ be a real normed space, $f:G\to\mathbb R$ with Fréchet derivative $D(z)$ at every $z$ and $c\|z_1-z_2\|^2\le\langle D(z_1)-D(z_2),z_1-z_2\rangle$. Then $f$ is $c$-strongly convex on $G$ (strongly convex in the sense of Mathlib): $f(az_1+bz_2)+\tfrac c2ab\|z_1-z_2\|^2\le af(z_1)+bf(z_2)$ for $a,b\ge0$, $a+b=1$. On a real Hilbert space the same holds with the derivative given by a gradient $\nabla f$.

## Why it matters

It identifies the strong monotonicity of the momentum map used in uniqueness and extragradient arguments with Mathlib's notion of strong convexity.

## Proof idea

By [[Strongly-Monotone-Derivative-Tangent-Bound]] with $Q=\|\cdot\|^2$ the field $g=D$ satisfies the hypothesis of [[Subgradient-Field-Uniform-Convexity]], whose conclusion is the definition of strong convexity.

## Fidelity

A project lemma: no printed source states this result, so the note lists no sources; it is a standard fact of convex analysis, recorded for the library's quadratic bounds. Mathlib's `StrongConvexOn s m f` is `UniformConvexOn` with modulus $\tfrac m2r^2$; the definition is not reproduced here, and $c$ may be negative or zero (then the statement is convexity or weak convexity). The domain is the whole space.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GradientQuadraticBounds`

**Lean:** `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv`, in `AnalysisBase.Convex.GradientQuadraticBounds`

```lean
AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv.{u_1} {G : Type u_1}
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → ℝ} {D : G → StrongDual ℝ G} {c : ℝ}
  (hD : ∀ (z : G), HasFDerivAt f (D z) z)
  (hmono : ∀ (z₁ z₂ : G), c * ‖z₁ - z₂‖ ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂)) : StrongConvexOn Set.univ c f
```

**Proof record:** [[Strongly-Monotone-Gradient-Strongly-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
