---
type: "theorem"
title: "The characteristic operator of Brownian motion on a circle"
summary: "For a one-dimensional Brownian motion B and y ∈ ℝ², the rotation of y by the angle B_t is the Itô diffusion in ℝ² with b(y) = -½ y and σ(y) = (-y_2, y_1)ᵀ. Its characteristic operator on C² functions is ½ (y_2² ∂_11 - 2 y_1 y_2 ∂_12 + y_1² ∂_22 - y_1 ∂_1 - y_2 ∂_2) (Øksendal, Example 7.5.5)."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "brownian-motion", "diffusion", "characteristic-operator", "oksendal"]
aliases: ["Oksendal Example 7.5.5", "characteristic operator of Brownian motion on the unit circle"]
lean: ["AnalysisBase.Stochastic.isItoDiffusion_brownian_circle", "AnalysisBase.Stochastic.hasCharacteristicOperatorAt_brownian_circle"]
challenge: "Challenges.AnalysisBase.Stochastic.CharacteristicOperatorCircle"
task: "OKSENDAL-BROWNIAN-MOTION-CIRCLE-CHARACTERISTIC-OPERATOR"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

1. Let $B$ be a one-dimensional Brownian motion for a filtration ([[Filtered-Brownian-Motion-Multidim]]), jointly measurable in $(t,\omega)$, with almost every path continuous, and let $y\in\mathbb R^2$. The process
$$Y_t=(y_1\cos B_t-y_2\sin B_t,\ y_1\sin B_t+y_2\cos B_t),$$
which is $y$ rotated by the angle $B_t$, is the Itô diffusion ([[Ito-Diffusion]])
$$dY_1=-\tfrac12Y_1\,dt-Y_2\,dB_t,\qquad dY_2=-\tfrac12Y_2\,dt+Y_1\,dB_t\qquad(5.1.13)$$
started at $y$. For $y=(1,0)$ it is $(\cos B_t,\sin B_t)$, Brownian motion on the unit circle ([[Brownian-Motion-Circle]]).
2. Let $Y$ be an Itô diffusion with these coefficients started at $y$, and let $f\in C^2(\mathbb R^2)$. Then the characteristic operator ([[Ito-Diffusion-Characteristic-Operator]]) of $Y$ is defined for $f$ at $y$, and
$$\mathcal Af(y)=\frac12\Big[y_2^2\frac{\partial^2f}{\partial y_1^2}-2y_1y_2\frac{\partial^2f}{\partial y_1\partial y_2}+y_1^2\frac{\partial^2f}{\partial y_2^2}-y_1\frac{\partial f}{\partial y_1}-y_2\frac{\partial f}{\partial y_2}\Big](y).$$

## Why it matters

In polar coordinates this operator is $\frac12\,\partial^2/\partial\theta^2$, which is half the Laplacian on the unit circle. As a diffusion in $\mathbb R^2$ the process is degenerate: $\sigma\sigma^T$ has rank at most one.

## Proof idea

1. Itô's formula for $x\mapsto y_1\cos x-y_2\sin x$ and $x\mapsto y_1\sin x+y_2\cos x$ gives the two equations, and $B_0=0$ gives $Y_0=y$. The coefficients $b(y)=-\frac12y$ and $\sigma(y)=(-y_2,y_1)^T$ are linear, and $|Y_t|=|y|$, so the other conditions hold.
2. By [[Ito-Diffusion-Characteristic-Operator-Formula]], $\mathcal Af=Lf$, with
$$\sigma\sigma^T=\begin{pmatrix}y_2^2&-y_1y_2\\-y_1y_2&y_1^2\end{pmatrix}.$$
The two mixed second derivatives are equal, since $f$ is $C^2$.

## Fidelity

Øksendal (6th edition), Example 7.5.5, printed p. 130: the process $Y=\binom{Y_1}{Y_2}$ of Example 5.1.4, the solution of (5.1.13), can be written $dY=-\frac12Y\,dt+KY\,dB$ with $K=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, which has the form $dY=b(Y)dt+\sigma(Y)dB$. The book reads off its characteristic operator, $\mathcal Af(y_1,y_2)=\frac12\big[y_2^2\frac{\partial^2f}{\partial y_1^2}-2y_1y_2\frac{\partial^2f}{\partial y_1\partial y_2}+y_1^2\frac{\partial^2f}{\partial y_2^2}-y_1\frac{\partial f}{\partial y_1}-y_2\frac{\partial f}{\partial y_2}\big]$. Differences, all deliberate and to be confirmed by the owner:

- *The starting point* is any $y\in\mathbb R^2$. The formula at $(y_1,y_2)$ is about the process started there, which is on the circle of radius $|y|$. The process of Example 5.1.4 is the one started at $(1,0)$.
- *The function $f$* is $C^2$ on $\mathbb R^2$. The book does not say for which $f$ the formula holds, and Theorem 7.5.4 gives it for these.
- 1 is not stated in the book in this form. It says that the process of 2 exists for every $y$, and that it is the one of Example 5.1.4 for $y=(1,0)$.
- *The Brownian motion* is a process with values in $\mathbb R^1$, as in [[Ito-Diffusion]], and in 1 its coordinate is written $B_t$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.CharacteristicOperatorCircle`

**Lean:** `AnalysisBase.Stochastic.isItoDiffusion_brownian_circle`, in `AnalysisBase.Stochastic.CharacteristicOperatorCircle`

```lean
AnalysisBase.Stochastic.isItoDiffusion_brownian_circle.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  (y : EuclideanSpace ℝ (Fin 2)) :
  AnalysisBase.Stochastic.IsItoDiffusion
    (fun t ω =>
      !₂[y.ofLp 0 * Real.cos ((B t ω).ofLp 0) - y.ofLp 1 * Real.sin ((B t ω).ofLp 0),
        y.ofLp 0 * Real.sin ((B t ω).ofLp 0) + y.ofLp 1 * Real.cos ((B t ω).ofLp 0)])
    (fun z => -(1 / 2) • z) (fun z i x => ![-z.ofLp 1, z.ofLp 0] i) 0 y B ℱ P
```

**Proof record:** [[Brownian-Motion-Circle-Characteristic-Operator.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[Ito-Diffusion]]
- [[Ito-Diffusion-Characteristic-Operator]]
<!-- generated:end -->
