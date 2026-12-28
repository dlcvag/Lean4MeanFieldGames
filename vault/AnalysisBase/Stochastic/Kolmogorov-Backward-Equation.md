---
type: "theorem"
title: "Kolmogorov's backward equation"
summary: "Let X be an Itô diffusion with generator A, let f be a C² function with compact support and let u(t, x) = E^x[f(X_t)]. Then u is differentiable in t with ∂u/∂t = E^x[A f(X_t)], the function u(t, ·) is in the domain of A, ∂u/∂t = A u, and u(0, x) = f(x) (Øksendal, (8.1.1) and Theorem 8.1.1 a))."
tags: ["analysis", "stochastic", "diffusion", "generator", "kolmogorov-equation", "semigroup", "oksendal"]
aliases: ["Oksendal Theorem 8.1.1 a)", "Oksendal (8.1.1)", "Oksendal (8.1.3)", "backward equation of a diffusion"]
lean: ["AnalysisBase.Stochastic.hasDerivWithinAt_integral_comp_of_isItoDiffusion", "AnalysisBase.Stochastic.kolmogorov_backward_of_isItoDiffusion"]
challenge: "Challenges.AnalysisBase.Stochastic.KolmogorovBackward"
task: "OKSENDAL-KOLMOGOROV-BACKWARD-EQUATION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $f\in C^2(\mathbb R^n)$ have compact support, and let $Af=Lf$ be the right side of (7.3.3) ([[Ito-Diffusion-Generator-Formula]]).

1. Let $X$ be the Itô diffusion $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $x$ ([[Ito-Diffusion]]). Then $t\mapsto E[f(X_t)]$ is differentiable on $[0,\infty)$, and
$$\frac{d}{dt}E[f(X_t)]=E[Af(X_t)].\qquad(8.1.1)$$
2. Let $X^y$, $y\in\mathbb R^n$, be the Itô diffusions with the same coefficients started at $y$, and let
$$u(t,y)=E[f(X^y_t)]=E^y[f(X_t)].\qquad(8.1.2)$$
Then $u(0,x)=f(x)$ (8.1.4). For every $t\ge0$ and $x\in\mathbb R^n$, the function $u(t,\cdot)$ is in $\mathcal D_A(x)$ ([[Ito-Diffusion-Generator]]), and
$$\frac{\partial u}{\partial t}(t,x)=A\big(u(t,\cdot)\big)(x).\qquad(8.1.3)$$
Both sides are $E^x[Af(X_t)]$.

At $t=0$ the derivative in time is the derivative from the right.

## Why it matters

It turns expectations over a diffusion into solutions of a parabolic equation, and back. It is the simplest case of the Feynman–Kac formula (Section 8.2). With $Q_tf=E^\cdot[f(X_t)]$, (8.1.1) and (8.1.3) are $\frac d{dt}Q_tf=Q_tAf=AQ_tf$, the two equations of a semigroup and its generator.

## Proof idea

1. Dynkin's formula ([[Dynkin-Formula]]) at the constant time $t$, with Fubini's theorem, is $u(t,x)=f(x)+\int_0^tE^x[Af(X_s)]\,ds$. The integrand is continuous in $s$, by dominated convergence: $Af=Lf$ is continuous and bounded, and the paths are continuous.
2. By the Markov property ([[Ito-Diffusion-Markov-Property]]) $E^x[u(t,X_r)]=E^x[f(X_{r+t})]=u(r+t,x)$. So
$$\frac{E^x[u(t,X_r)]-u(t,x)}r=\frac{u(t+r,x)-u(t,x)}r\longrightarrow\frac{\partial u}{\partial t}(t,x)\qquad(r\downarrow0),$$
and the limit on the left is $A(u(t,\cdot))(x)$, by definition.

## Fidelity

Øksendal (6th edition), p. 141: Dynkin's formula (7.4.1) with $\tau=t$ and $f\in C_0^2(\mathbb R^n)$ shows that $u(t,x)=E^x[f(X_t)]$ has the time derivative $\frac{\partial u}{\partial t}=E^x[Af(X_t)]$ (8.1.1). Theorem 8.1.1 (Kolmogorov's backward equation), pp. 141 to 142: for $f\in C_0^2(\mathbb R^n)$, part a) takes $u(t,x)=E^x[f(X_t)]$ (8.1.2) and states that $u(t,\cdot)\in\mathcal D_A$ for each $t$, with $\frac{\partial u}{\partial t}=Au$ for $t>0$, $x\in\mathbb R^n$ (8.1.3), and $u(0,x)=f(x)$ for $x\in\mathbb R^n$ (8.1.4). In (8.1.3), $A$ acts on $u(t,x)$ as a function of $x$. Differences, all deliberate and to be confirmed by the owner:

- *Only part a)* is here. Part b), the uniqueness of bounded solutions in $C^{1,2}$, is an item of its own.
- (8.1.3) is also proved at $t=0$, with the derivative from the right. For $t>0$ the derivative within $[0,\infty)$ is the usual one.
- *Times* are nonnegative real numbers. In Lean $u$ is a function of $t\in[0,\infty)$, and its derivative is the one of $s\mapsto u(\max(s,0),x)$ within $[0,\infty)$.
- *The common value* $E^x[Af(X_t)]$ of both sides is part of the statement of 2.
- *The family* $X^y$ is on one probability space, with one Brownian motion, as Theorem 5.2.1 gives it ([[Ito-Diffusion-Homogeneity]]). $u$ depends only on the laws.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.KolmogorovBackward`

**Lean:** `AnalysisBase.Stochastic.hasDerivWithinAt_integral_comp_of_isItoDiffusion`, in `AnalysisBase.Stochastic.KolmogorovBackward`

```lean
AnalysisBase.Stochastic.hasDerivWithinAt_integral_comp_of_isItoDiffusion.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX : AnalysisBase.Stochastic.IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (t : NNReal) :
  HasDerivWithinAt (fun s => ∫ (ω : Ω), f (X s.toNNReal ω) ∂P)
    (∫ (ω : Ω), AnalysisBase.Stochastic.diffusionOperator b σ f (X t ω) ∂P) (Set.Ici 0) ↑t
```

**Proof record:** [[Kolmogorov-Backward-Equation.proof]]

## Lean dependencies

- [[Ito-Diffusion]]
- [[Ito-Diffusion-Generator]]
<!-- generated:end -->
