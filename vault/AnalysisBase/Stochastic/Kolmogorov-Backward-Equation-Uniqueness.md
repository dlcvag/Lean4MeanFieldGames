---
type: "theorem"
title: "Uniqueness for Kolmogorov's backward equation"
summary: "Let X be an Itô diffusion with generator A. A bounded function w(t, x) of class C^{1,2} with ∂w/∂t = A w for t > 0 and w(0, x) = f(x) is E^x[f(X_t)]. The generator is defined on every bounded C² function, and is L there (Øksendal, Theorem 8.1.1 b))."
tags: ["analysis", "stochastic", "diffusion", "generator", "kolmogorov-equation", "uniqueness", "oksendal"]
aliases: ["Oksendal Theorem 8.1.1 b)", "uniqueness for the backward equation", "generator on bounded C² functions"]
lean: ["AnalysisBase.Stochastic.hasGeneratorAt_of_isItoDiffusion_of_bounded", "AnalysisBase.Stochastic.eq_integral_comp_of_kolmogorov_backward"]
challenge: "Challenges.AnalysisBase.Stochastic.KolmogorovBackwardUniqueness"
task: "OKSENDAL-KOLMOGOROV-BACKWARD-EQUATION-UNIQUENESS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X^y$, $y\in\mathbb R^n$, be the Itô diffusions $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $y$ ([[Ito-Diffusion]]), with generator $A$ ([[Ito-Diffusion-Generator]]), and let $Lf$ be the right side of (7.3.3).

1. Let $f\in C^2(\mathbb R^n)$ be bounded. Then $f\in\mathcal D_A(x)$ and $Af(x)=Lf(x)$ for every $x$.
2. Let $w:[0,\infty)\times\mathbb R^n\to\mathbb R$ be bounded and continuous, with $w(t,\cdot)\in C^2(\mathbb R^n)$ for every $t>0$, and with $\frac{\partial w}{\partial t}$ defined and continuous on $(0,\infty)\times\mathbb R^n$. Suppose that
$$\frac{\partial w}{\partial t}=Aw\quad(t>0,\ y\in\mathbb R^n),\qquad(8.1.3)$$
where the right side is $A$ applied to $w(t,\cdot)$, and that $w(0,y)=f(y)$ for every $y$ (8.1.4). Then
$$w(t,x)=E^x[f(X_t)],\qquad t\ge0,\ x\in\mathbb R^n.$$

## Why it matters

With part a) ([[Kolmogorov-Backward-Equation]]) it identifies $E^x[f(X_t)]$ with the bounded solution of a parabolic equation, so that either side can be computed from the other. Boundedness cannot be left out: the heat equation has nonzero solutions with $w(0,\cdot)=0$ that grow fast.

## Proof idea

1. Let $\chi$ be smooth with compact support, $0\le\chi\le1$ and $\chi=1$ near $x$. Theorem 7.3.3 ([[Ito-Diffusion-Generator-Formula]]) holds for $f\chi$ and for $\chi$, with $L(f\chi)(x)=Lf(x)$ and $L\chi(x)=0$. If $|f|\le M$, then $|E[f(1-\chi)(X_t)]|\le M(1-E[\chi(X_t)])=o(t)$.
2. By 1, $\partial_tw(t,\cdot)=Lw(t,\cdot)$ for $t>0$. Fix $T>0$, and let $\tau$ be the first exit time from a ball around $x$. Let $F(r)=E[w(T-r\wedge\tau,X_{r\wedge\tau})]$. Dynkin's formula ([[Dynkin-Formula]]) for the function $w(T-r,\cdot)$, and the fundamental theorem of calculus in time, give
$$F(r+h)-F(r)=E\Big[\int_{r\wedge\tau}^{(r+h)\wedge\tau}\big(\partial_tw(T-r,X_v)-\partial_tw(T-v,X_{(r+h)\wedge\tau})\big)\,dv\Big]=o(h).$$
So the continuous function $F$ has right derivative $0$, and is constant: $w(T,x)=E[w(T-T\wedge\tau,X_{T\wedge\tau})]$. Let the radius of the ball tend to $\infty$. Then $T\wedge\tau=T$ in the end, for almost every path, and $w$ is bounded, so $w(T,x)=E[w(0,X_T)]$.

## Fidelity

Øksendal (6th edition), Theorem 8.1.1, printed p. 142: "b) Moreover, if $w(t,x)\in C^{1,2}(\mathbb R\times\mathbb R^n)$ is a bounded function satisfying (8.1.3), (8.1.4) then $w(t,x)=u(t,x)$, given by (8.1.2)." Differences, all deliberate and to be confirmed by the owner:

- *The regularity of $w$* is asked only where it is used. Every bounded $w\in C^{1,2}(\mathbb R\times\mathbb R^n)$ has the properties in 2.
- *The function $f$* is $w(0,\cdot)$, with no condition of its own. In the book $f\in C_0^2(\mathbb R^n)$.
- *$Aw$* is the generator of Definition 7.3.1 applied to $w(t,\cdot)$, as the book says for (8.1.3). The book's proof uses it as the differential operator $L$. This needs 1, since Theorem 7.3.3 is only for functions with compact support, and 1 is not in the book.
- *The proof.* The book applies Dynkin's formula to the diffusion $(s-t,X_t)$ in $\mathbb R^{n+1}$ and the function $w$, which is $C^{1,2}$ and need not be $C^2$. Here the formula is used for the functions $w(t,\cdot)$ only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.KolmogorovBackwardUniqueness`

**Lean:** `AnalysisBase.Stochastic.hasGeneratorAt_of_isItoDiffusion_of_bounded`, in `AnalysisBase.Stochastic.KolmogorovBackwardUniqueness`

```lean
AnalysisBase.Stochastic.hasGeneratorAt_of_isItoDiffusion_of_bounded.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX : AnalysisBase.Stochastic.IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  (hf : ContDiff ℝ 2 f) (hfb : ∃ M, ∀ (y : EuclideanSpace ℝ (Fin n)), |f y| ≤ M) :
  AnalysisBase.Stochastic.HasGeneratorAt X P f x (AnalysisBase.Stochastic.diffusionOperator b σ f x)
```

**Proof record:** [[Kolmogorov-Backward-Equation-Uniqueness.proof]]

## Lean dependencies

- [[Ito-Diffusion]]
- [[Ito-Diffusion-Generator]]
<!-- generated:end -->
