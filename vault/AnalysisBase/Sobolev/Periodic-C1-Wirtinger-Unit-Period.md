---
type: "theorem"
title: "Sharp Wirtinger inequality for C¹ periodic functions of period one"
summary: "A C¹, 1-periodic function with mean zero on [0,1] has 4π² times its squared L² norm at most the squared L² norm of its derivative."
tags: ["analysis", "sobolev-spaces", "fourier-series", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.wirtinger_unit_period"]
challenge: "Challenges.AnalysisBase.Sobolev.PeriodicC1Wirtinger"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $f:\mathbb R\to\mathbb R$ be of class $C^1$ and $1$-periodic, $f(x+1)=f(x)$ for all $x$, with
$\int_0^1 f(a)\,da=0$. Then
$$
4\pi^2\int_0^1 f(a)^2\,da\le\int_0^1 f'(a)^2\,da .
$$
Both integrals are over $[0,1]$. No other hypothesis is made, and the inequality is between finite
real numbers.

## Why it matters

This is the one-dimensional case of the sharp Poincaré–Wirtinger inequality on the torus, for the
classical $C^1$ functions: the constant $4\pi^2$ is the first nonzero eigenvalue of $-d^2/dx^2$ on the
unit circle, attained by $\sin 2\pi x$ and $\cos 2\pi x$. It is the base case of the induction in
[[Periodic-C1-Poincare-Sharp]] and the continuous limit of the discrete inequality with
constant $4N^2\sin^2(\pi/N)$.

## Proof idea

Parseval's identity on $[0,1]$ for the complex Fourier coefficients $c_n$ of $f$ and of $f'$
(Mathlib's `hasSum_sq_fourierCoeffOn`). Integration by parts, with the boundary term cancelling
because $f(1)=f(0)$, gives $c_n(f')=2\pi i n\,c_n(f)$ for $n\ne0$ (`fourierCoeffOn_of_hasDerivAt`),
and $c_0(f)=\int_0^1 f=0$. So $4\pi^2|c_n(f)|^2\le|c_n(f')|^2$ for every $n\in\mathbb Z$, since
$n^2\ge1$ for $n\ne0$, and summing over $n$ gives the claim.

## Fidelity

No printed source in the project's bibliography states this exact $C^1$ form with the sharp constant;
it is a project lemma. It is the classical Wirtinger inequality, stated here for the period $1$
instead of $2\pi$: with $g(\theta)=f(\theta/2\pi)$ the inequality above is
$\int_0^{2\pi}g^2\le\int_0^{2\pi}(g')^2$. The Lean statement is exactly the one displayed:
`ContDiff ℝ 1 f` gives a continuous derivative, so every integral exists, `Function.Periodic f 1`
is the periodicity, and the mean-zero hypothesis is `∫ a in 0..1, f a = 0`. The constant $4\pi^2$
is sharp, as the example $f(x)=\sin 2\pi x$ shows, where equality holds. The result was found in a
private formalization, whose own proof was replaced by the Fourier argument above.

In Lean the derivative is `deriv f` and both integrals are interval integrals over $[0,1]$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.PeriodicC1Wirtinger`

**Lean:** `AnalysisBase.Sobolev.wirtinger_unit_period`, in `AnalysisBase.Sobolev.PeriodicC1Wirtinger`

```lean
AnalysisBase.Sobolev.wirtinger_unit_period {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
  (hper : Function.Periodic f 1) (hmean : ∫ (a : ℝ) in 0..1, f a = 0) :
  4 * Real.pi ^ 2 * ∫ (a : ℝ) in 0..1, f a ^ 2 ≤ ∫ (a : ℝ) in 0..1, deriv f a ^ 2
```

**Proof record:** [[Periodic-C1-Wirtinger-Unit-Period.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
