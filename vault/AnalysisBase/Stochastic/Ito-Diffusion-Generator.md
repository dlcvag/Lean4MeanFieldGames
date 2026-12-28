---
type: "definition"
title: "The generator of an Itô diffusion"
summary: "The generator A of an Itô diffusion X is A f(x) = lim (E^x[f(X_t)] - f(x)) / t as t decreases to 0. The function f is in the domain at x if the limit exists. The differential operator of the diffusion dX = b(X) dt + σ(X) dB is L f = ∑ b_i ∂_i f + ½ ∑ (σ σᵀ)_{ij} ∂_ij f (Øksendal, Definition 7.3.1, (7.3.3) and p. 127)."
tags: ["analysis", "stochastic", "diffusion", "generator", "differential-operator", "oksendal"]
aliases: ["Oksendal Definition 7.3.1", "infinitesimal generator", "generator of a diffusion", "differential operator of a diffusion"]
lean: ["AnalysisBase.Stochastic.HasGeneratorAt", "AnalysisBase.Stochastic.HasGeneratorAt.mk", "AnalysisBase.Stochastic.diffusionOperator"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X=(X_t)_{t\ge0}$ be a process on $(\Omega,P)$ with values in a set $E$, started at the point $x\in E$, and let $f:E\to\mathbb R$. Suppose that $E[f(X_t)]$ exists for all small $t>0$. The **generator** $A$ of $X$ at $f$ and $x$ is
$$Af(x)=\lim_{t\downarrow0}\frac{E[f(X_t)]-f(x)}t,$$
if this limit exists in $\mathbb R$. Then $f$ is in $\mathcal D_A(x)$. For a diffusion, started at each point $x$ in turn, $\mathcal D_A$ is the set of the functions $f$ that are in $\mathcal D_A(x)$ for every $x$.

Let $b:\mathbb R^n\to\mathbb R^n$ and $\sigma:\mathbb R^n\to\mathbb R^{n\times m}$. The **differential operator** $L$ of the diffusion $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ is, for $f\in C^2(\mathbb R^n)$,
$$Lf(x)=\sum_ib_i(x)\frac{\partial f}{\partial x_i}(x)+\frac12\sum_{i,j}(\sigma\sigma^T)_{ij}(x)\frac{\partial^2f}{\partial x_i\partial x_j}(x).$$

## Why it matters

The generator connects a diffusion with a second order partial differential operator: $Af=Lf$ for $f\in C^2$ with compact support ([[Ito-Diffusion-Generator-Formula]]). Dynkin's formula, Kolmogorov's backward equation, the Dirichlet problem and the equations of optimal stopping and control are all stated with $A$ or $L$.

## Behaviour

In Lean the generator is the predicate `HasGeneratorAt X P f x a : Prop`, for `X : ℝ≥0 → Ω → E`, `f : E → ℝ`, `x : E` and `a : ℝ`, which says that the limit exists and is `a`, as Mathlib's `HasDerivAt f a x` does for the derivative. It is a structure with the fields `eventually_integrable` and `tendsto`. So $f\in\mathcal D_A(x)$ is `∃ a, HasGeneratorAt X P f x a`, and there is only one such `a`. For a family `Y` of diffusions, `Y x` started at `x`, $f\in\mathcal D_A$ is `∀ x, ∃ a, HasGeneratorAt (Y x) P' f x a`.

The operator is `diffusionOperator b σ f x : ℝ`, with the diffusion coefficient written `σ x i l` and $(\sigma\sigma^T)_{ij}(x)$ written `∑ l, σ x i l * σ x j l`. The partial derivatives are `fderiv ℝ f x (EuclideanSpace.single i 1)`, and the same again for the second ones, in the direction $i$ and then $j$, as in [[Ito-Formula-Multidim]]. Lean's derivative is $0$ where a function isn't differentiable, so `diffusionOperator` has its meaning only for $f$ that is twice differentiable at $x$.

For example, $A f(x)=0$ for a constant $f$ and every process on a probability space. For the process $X_t=x+t$ in $\mathbb R$, $Af(x)$ is the right derivative of $f$ at $x$.

## Fidelity

Øksendal (6th edition), Definition 7.3.1, printed p. 124: the generator of a time-homogeneous Itô diffusion $X_t$ in $\mathbb R^n$ is $Af(x)=\lim_{t\downarrow0}\frac{E^x[f(X_t)]-f(x)}t$. The book writes $\mathcal D_A(x)$ for the functions $f:\mathbb R^n\to\mathbb R$ that have this limit at the point $x$, and $\mathcal D_A$ for those that have it at every $x\in\mathbb R^n$. On page 127, $L=L_X$ is the differential operator in (7.3.3). Differences, all deliberate and to be confirmed by the owner:

- The existence of $E[f(X_t)]$ for small $t>0$ is a condition. The book leaves it to the reader. Lean's integral of a function that isn't integrable is $0$, so without it the limit could exist for the wrong reason.
- The predicate is for one process $X$ and one point $x$. The book's $E^x$ is the expectation for the diffusion started at $x$, so $X$ is that diffusion when $x$ is fixed. That $X_0=x$ is a hypothesis of the theorems, through [[Ito-Diffusion]], and not part of the predicate.
- $X$ is any process, with values in any set $E$, and need not be an Itô diffusion.
- The limit is pointwise in $x$, as in the book. The generator of a semigroup on a normed space ([[Semigroup-Generator]]) is the limit in norm, and is another notion.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.HasGeneratorAt`, in `AnalysisBase.Spec.Stochastic.Generator`

```lean
AnalysisBase.Stochastic.HasGeneratorAt.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  {mΩ : MeasurableSpace Ω} (X : NNReal → Ω → E) (P : MeasureTheory.Measure Ω) (f : E → ℝ) (x : E)
  (a : ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
