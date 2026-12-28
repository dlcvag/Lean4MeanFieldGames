---
type: "theorem"
title: "The Feynman–Kac formula"
summary: "Let X be an Itô diffusion with generator A, let f be a C² function with compact support, let q be continuous and bounded below, and let v(t, x) = E^x[exp(-∫_0^t q(X_s) ds) f(X_t)]. Then v(t, ·) is in the domain of A, ∂v/∂t = A v - q v, and v(0, x) = f(x) (Øksendal, Theorem 8.2.1 a))."
tags: ["analysis", "stochastic", "diffusion", "generator", "feynman-kac", "semigroup", "oksendal"]
aliases: ["Oksendal Theorem 8.2.1 a)", "Oksendal (8.2.1)", "Oksendal (8.2.2)", "Feynman-Kac formula"]
lean: ["AnalysisBase.Stochastic.feynman_kac_of_isItoDiffusion"]
challenge: "Challenges.AnalysisBase.Stochastic.FeynmanKac"
task: "OKSENDAL-FEYNMAN-KAC-FORMULA"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X^y$, $y\in\mathbb R^n$, be the Itô diffusions $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $y$ ([[Ito-Diffusion]]), with generator $A$ ([[Ito-Diffusion-Generator]]). Let $f\in C^2(\mathbb R^n)$ have compact support, let $q:\mathbb R^n\to\mathbb R$ be continuous and bounded below, and let
$$v(t,y)=E^y\Big[\exp\Big(-\int_0^tq(X_s)\,ds\Big)f(X_t)\Big].\qquad(8.2.1)$$
Then $v(0,x)=f(x)$ (8.2.3). For every $t\ge0$ and $x\in\mathbb R^n$, the function $v(t,\cdot)$ is in $\mathcal D_A(x)$, and
$$\frac{\partial v}{\partial t}(t,x)=A\big(v(t,\cdot)\big)(x)-q(x)\,v(t,x).\qquad(8.2.2)$$
Both sides are $E^x\big[\exp\big(-\int_0^tq(X_s)\,ds\big)(Af-qf)(X_t)\big]$, where $Af=Lf$ is the right side of (7.3.3) ([[Ito-Diffusion-Generator-Formula]]).

At $t=0$ the derivative in time is the derivative from the right.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

It is Kolmogorov's backward equation ([[Kolmogorov-Backward-Equation]]) with a potential $q$: a parabolic equation with a term of order zero is solved by an expectation over the paths, weighted by $\exp(-\int_0^tq(X_s)ds)$. For $q\ge0$ the weight is the probability that a particle that is killed at the rate $q$ is alive at time $t$.

## Proof idea

Let $Z_t=\exp(-\int_0^tq(X_s)\,ds)$.

1. *The derivative in time.* $E^x[Z_tf(X_t)]=f(x)+\int_0^tE^x[Z_s(Lf-qf)(X_s)]\,ds$. Let $I_t=\int_0^tLf(X_r)\,dr$. The process $M_t=f(X_t)-I_t$ is a martingale, by Itô's formula, as for [[Dynkin-Formula]]. On a continuous path the product rule gives, for every constant $c$,
$$Z_t\,(c+I_t)=c+\int_0^tZ_s\big(Lf(X_s)-q(X_s)(c+I_s)\big)\,ds.$$
Take $c=M_t$, so that the left side is $Z_tf(X_t)$, and take expectations. The integrals can be exchanged, since $\int_0^tq(X_s)Z_s\,ds=1-Z_t\le1$ and $q$ is bounded below. The factor $Z_sq(X_s)$ is known at time $s$, so the martingale property replaces $M_t$ by $M_s$, and $M_s+I_s=f(X_s)$. The integrand $s\mapsto E^x[Z_s(Lf-qf)(X_s)]$ is continuous, since $Lf-qf$ is continuous and bounded.
2. *The Markov property* ([[Ito-Diffusion-Strong-Markov-Property]]) for functionals of the path gives
$$E^x[v(t,X_r)]=E^x\Big[\exp\Big(-\int_r^{r+t}q(X_s)\,ds\Big)f(X_{r+t})\Big]=E^x\big[Z_{r+t}Z_r^{-1}f(X_{r+t})\big].$$
3. So
$$\frac{E^x[v(t,X_r)]-v(t,x)}r=\frac{v(t+r,x)-v(t,x)}r+E^x\Big[Z_{r+t}Z_r^{-1}f(X_{r+t})\,\frac{1-Z_r}r\Big].$$
The first term tends to $\frac{\partial v}{\partial t}(t,x)$. In the second, $(1-Z_r)/r\to q(x)$ on almost every path as $r\downarrow0$, and the rest tends to $Z_tf(X_t)$ boundedly. If $q$ is not bounded above, $(1-Z_r)/r$ is not bounded, but it tends to $q(x)$ in $L^1$: it is bounded below, and at most $(1-Z_r\chi(X_r))/r$ for a cutoff function $\chi$ that is $1$ near $x$, whose expectation tends to $q(x)$ by 1.

## Fidelity

Øksendal (6th edition), Theorem 8.2.1 (The Feynman-Kac formula), printed p. 145: "Let $f\in C_0^2(\mathbb R^n)$ and $q\in C(\mathbb R^n)$. Assume that $q$ is lower bounded. a) Put $v(t,x)=E^x\big[\exp\big(-\int_0^tq(X_s)ds\big)f(X_t)\big]$. (8.2.1) Then $\frac{\partial v}{\partial t}=Av-qv$; $t>0$, $x\in\mathbb R^n$ (8.2.2) $v(0,x)=f(x)$; $x\in\mathbb R^n$ (8.2.3)". Differences, all deliberate and to be confirmed by the owner:

- *Only part a)* is here. Part b), the uniqueness of solutions in $C^{1,2}$ that are bounded on $K\times\mathbb R^n$ for compact $K$, is an item of its own.
- *That $v(t,\cdot)\in\mathcal D_A$* is part of the statement. The book's (8.2.2) uses it.
- (8.2.2) is also stated at $t=0$, with the derivative from the right. For $t>0$ the derivative within $[0,\infty)$ is the usual one.
- *Times* are nonnegative real numbers. In Lean $v$ is a function of $t\in[0,\infty)$, and its derivative is the one of $s\mapsto v(\max(s,0),x)$ within $[0,\infty)$.
- *The common value* of both sides is part of the statement.
- *The family* $X^y$ is on one probability space, with one Brownian motion, as Theorem 5.2.1 gives it ([[Ito-Diffusion-Homogeneity]]). $v$ depends only on the laws.
- *The book's proof* says that $\frac1rf(X_{t+r})Z_{t+r}\big(\exp(\int_0^rq(X_s)ds)-1\big)$ converges "pointwise boundedly". This is so for bounded $q$. If $q$ is not bounded above, the quotient need not be bounded, and step 3 replaces the argument. The theorem itself is true as stated.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.FeynmanKac`

**Lean:** `AnalysisBase.Stochastic.feynman_kac_of_isItoDiffusion`, in `AnalysisBase.Stochastic.FeynmanKac`

```lean
AnalysisBase.Stochastic.feynman_kac_of_isItoDiffusion.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  {X : EuclideanSpace ℝ (Fin n) → NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX :
    ∀ (y : EuclideanSpace ℝ (Fin n)), AnalysisBase.Stochastic.IsItoDiffusion (X y) b σ 0 y B ℱ P)
  {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
  {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : Continuous q)
  (hqb : ∃ C, ∀ (y : EuclideanSpace ℝ (Fin n)), C ≤ q y) {v : NNReal → EuclideanSpace ℝ (Fin n) → ℝ}
  (hv :
    ∀ (t : NNReal) (y : EuclideanSpace ℝ (Fin n)),
      v t y =
        ∫ (ω : Ω),
          Real.exp (-∫ (s : NNReal), q (X y s ω) ∂AnalysisBase.Stochastic.timeVolume 0 t) *
            f (X y t ω) ∂P) :
  (∀ (x : EuclideanSpace ℝ (Fin n)), v 0 x = f x) ∧
    ∀ (t : NNReal) (x : EuclideanSpace ℝ (Fin n)),
      ∃ a,
        a - q x * v t x =
            ∫ (ω : Ω),
              Real.exp (-∫ (s : NNReal), q (X x s ω) ∂AnalysisBase.Stochastic.timeVolume 0 t) *
                (AnalysisBase.Stochastic.diffusionOperator b σ f (X x t ω) -
                  q (X x t ω) * f (X x t ω)) ∂P ∧
          AnalysisBase.Stochastic.HasGeneratorAt (X x) P (v t) x a ∧
            HasDerivWithinAt (fun s => v s.toNNReal x) (a - q x * v t x) (Set.Ici 0) ↑t
```

**Proof record:** [[Feynman-Kac-Formula.proof]]

## Lean dependencies

- [[Ito-Class]]
- [[Ito-Diffusion]]
- [[Ito-Diffusion-Generator]]
<!-- generated:end -->
