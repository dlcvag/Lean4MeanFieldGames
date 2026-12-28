---
type: "theorem"
title: "Convexity inequalities from a subgradient field"
summary: "A field of linear functionals bounding f below by tangent planes plus a quadratic gives the two-point strong convexity inequality."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.uniform_convex_of_subgradient", "AnalysisBase.Convex.convexOn_of_subgradient", "AnalysisBase.Convex.uniform_convex_snd_of_strongMonotone"]
challenge: "Challenges.AnalysisBase.Convex.GradientQuadraticBounds"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $G$ be a real normed space, $f:G\to\mathbb R$, and $g(z)$ a linear functional for each $z$ such that $f(z)+g(z)(w-z)+\tfrac c2Q(w-z)\le f(w)$ for all $z,w$, where $Q(sw)=s^2Q(w)$ for all real $s$. Then for $a,b\ge0$ with $a+b=1$,
$$f(az_1+bz_2)+\tfrac c2\,ab\,Q(z_1-z_2)\le af(z_1)+bf(z_2).$$
With $c=0$ and $Q=0$ a field $g$ with $f(z)+g(z)(w-z)\le f(w)$ makes $f$ convex on $G$. For $L:E\times F\to\mathbb R$ with derivative $D$: if $c\|a_1-a_2\|^2\le(D(z_1)-D(z_2))(z_1-z_2)$ for all pairs $z_1=(x_1,a_1)$, $z_2=(x_2,a_2)$ in $E\times F$ (for $c>0$ the derivative of $L$ is then monotone and coercive in the second component; for general real $c$ it is only this lower bound; strong monotonicity in the second variable with the first held fixed is not enough, as $L(x,a)=-x^2+a^2$ shows), then $L(az_1+bz_2)+\tfrac c2ab\|a_1-a_2\|^2\le aL(z_1)+bL(z_2)$.

## Why it matters

It turns the first-order bound of [[Strongly-Monotone-Derivative-Tangent-Bound]] into the inequality that is used for the Lagrangian, which is strongly convex in the control and only convex jointly.

## Proof idea

Test the hypothesis at $z=az_1+bz_2$ against $z_1$ and $z_2$, multiply by $a$ and $b$ and add. The linear terms cancel since $a(z_1-z)+b(z_2-z)=0$, and $z_1-z=b(z_1-z_2)$, $z_2-z=-a(z_1-z_2)$ give $aQ(z_1-z)+bQ(z_2-z)=abQ(z_1-z_2)$.

## Fidelity

A project lemma: no printed source states this result; it was proved in a paper formalization as a step towards the uniform convexity of a Lagrangian, and is recorded here in the generality the proof gives. The general convexity statement here does not assume differentiability; for a differentiable $f$ it is the sufficiency half of `AnalysisBase.Convex.convexOn_iff_tangent_le`. The third lean name is the product-space instance of the first with $Q(x,a)=\|a\|^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GradientQuadraticBounds`

**Lean:** `AnalysisBase.Convex.uniform_convex_of_subgradient`, in `AnalysisBase.Convex.GradientQuadraticBounds`

```lean
AnalysisBase.Convex.uniform_convex_of_subgradient.{u_1} {G : Type u_1} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : G → ℝ} {g : G → G →ₗ[ℝ] ℝ} {c : ℝ} {Q : G → ℝ}
  (hQ : ∀ (s : ℝ) (w : G), Q (s • w) = s ^ 2 * Q w)
  (hsub : ∀ (z w : G), f z + (g z) (w - z) + c / 2 * Q (w - z) ≤ f w) {a b : ℝ} (ha : 0 ≤ a)
  (hb : 0 ≤ b) (hab : a + b = 1) (z₁ z₂ : G) :
  f (a • z₁ + b • z₂) + c / 2 * a * b * Q (z₁ - z₂) ≤ a * f z₁ + b * f z₂
```

**Proof record:** [[Subgradient-Field-Uniform-Convexity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
