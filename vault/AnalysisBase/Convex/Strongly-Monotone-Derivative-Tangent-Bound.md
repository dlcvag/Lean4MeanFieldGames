---
type: "theorem"
title: "Tangent bound from a strongly monotone derivative"
summary: "If the derivative of f is strongly monotone, f lies above its tangent plus a quadratic."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.tangent_quad_le_of_strongMonotone", "AnalysisBase.Convex.tangent_quad_le_of_strongMonotone_snd", "AnalysisBase.Convex.tangent_quad_le_of_strongMonotone_gradient"]
challenge: "Challenges.AnalysisBase.Convex.GradientQuadraticBounds"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $G$ be a real normed space, $f : G \to \mathbb R$ with Fréchet derivative $D(z)\in G^*$ at every $z$, $c\in\mathbb R$, and $Q : G\to\mathbb R$ with $Q(sw)=s^2Q(w)$ for $s\ge 0$. If
$$c\,Q(z_1-z_2)\le \langle D(z_1)-D(z_2),\,z_1-z_2\rangle\qquad\text{for all } z_1,z_2,$$
then $f(x)+\langle D(x),y-x\rangle+\tfrac c2 Q(y-x)\le f(y)$ for all $x,y$.

Two instances are also stated. For $Q=\|\cdot\|^2$ on a real Hilbert space with gradient $\nabla f$: if $c\|z_1-z_2\|^2\le\langle\nabla f(z_1)-\nabla f(z_2),z_1-z_2\rangle$ then $f(x)+\langle\nabla f(x),y-x\rangle+\tfrac c2\|y-x\|^2\le f(y)$. For $L : E\times F\to\mathbb R$ with derivative $D$ and $Q(x,a)=\|a\|^2$: if $c\|a_1-a_2\|^2\le(D(z_1)-D(z_2))(z_1-z_2)$ for all pairs $z_1=(x_1,a_1)$, $z_2=(x_2,a_2)$ in $E\times F$ (for $c>0$ the derivative of $L$ is then monotone and coercive in the second component; for general real $c$ it is only this lower bound; strong monotonicity in the second variable with the first held fixed is not enough, as $L(x,a)=-x^2+a^2$ shows), then $L(z)+D(z)(w-z)+\tfrac c2\|w_2-z_2\|^2\le L(w)$ for all $z,w$.

## Why it matters

It is the first-order form of strong convexity of the Lagrangian in the control variable, used in extragradient and gradient-flow arguments for mean field games of controls.

## Proof idea

Put $\varphi(t)=f(x+t(y-x))-f(x)-t\langle D(x),y-x\rangle-\tfrac c2t^2Q(y-x)$. Then $\varphi(0)=0$ and, for $t\in(0,1)$, $\varphi'(t)=\langle D(x+tw)-D(x),w\rangle-ctQ(w)\ge0$ by the hypothesis at the pair $(x+tw,x)$, divided by $t$. Hence $\varphi(1)\ge\varphi(0)$.

## Fidelity

No inner product is needed in the general form, only the pairing of the derivative; the gradient form uses `HasGradientAt` in a complete inner product space. The hypotheses give no vacuity: they hold, for instance, for $f=\tfrac c2\|\cdot\|^2$. The converse (strong convexity gives the tangent bound) is TauCeti's `StrongConvexOn.add_add_le_of_hasFDerivWithinAt`. A project lemma, generalized from a paper formalization to normed spaces and product spaces.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GradientQuadraticBounds`

**Lean:** `AnalysisBase.Convex.tangent_quad_le_of_strongMonotone`, in `AnalysisBase.Convex.GradientQuadraticBounds`

```lean
AnalysisBase.Convex.tangent_quad_le_of_strongMonotone.{u_1} {G : Type u_1} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : G → ℝ} {D : G → StrongDual ℝ G} {c : ℝ} {Q : G → ℝ}
  (hQ : ∀ (s : ℝ) (w : G), 0 ≤ s → Q (s • w) = s ^ 2 * Q w) (hD : ∀ (z : G), HasFDerivAt f (D z) z)
  (hmono : ∀ (z₁ z₂ : G), c * Q (z₁ - z₂) ≤ (D z₁ - D z₂) (z₁ - z₂)) (x y : G) :
  f x + (D x) (y - x) + c / 2 * Q (y - x) ≤ f y
```

**Proof record:** [[Strongly-Monotone-Derivative-Tangent-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
