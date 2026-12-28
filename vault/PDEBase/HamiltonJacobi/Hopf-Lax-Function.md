---
type: "definition"
title: "Hopf–Lax function"
summary: "The Hopf–Lax function u(x, t) = inf over y of t L((x − y)/t) + g(y) for t > 0, extended by g for t ≤ 0."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax", "PDEBase.HamiltonJacobi.hopfLaxInf"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $L, \varphi : \mathbb{R}^n \to \mathbb{R}$. For $x \in \mathbb{R}^n$ and $\tau \in \mathbb{R}$, the **Hopf–Lax infimum** is
$$
\inf_{y \in \mathbb{R}^n} \Bigl\{ \tau\, L\Bigl(\frac{x - y}{\tau}\Bigr) + \varphi(y) \Bigr\},
$$
taken as an infimum of real numbers. For $L, g : \mathbb{R}^n \to \mathbb{R}$, the **Hopf–Lax function** is
$$
u(x, t) := \begin{cases} \inf_{y \in \mathbb{R}^n} \bigl\{ t\, L\bigl(\frac{x - y}{t}\bigr) + g(y) \bigr\} & \text{if } t > 0, \\ g(x) & \text{if } t \le 0. \end{cases}
$$

Each infimum is the infimum of real numbers when the objective is bounded below in $y$. When it is not, the infimum is $-\infty$, which is not a real number, and the definition takes Lean's value $0$ for it, which is not even a lower bound: with $L\equiv0$ and $g(y)=y$, the objective at $x=0$, $t=1$ is $y$, and the value is $0$. Under the hypotheses of the source, $L$ convex and superlinear and $g$ Lipschitz, the objective is bounded below and its infimum is attained. The library's theorems about the values of $u$ assume these hypotheses, or a growth bound $K\Vert q\Vert-M\le L(q)$ for every $K$ in place of superlinearity, or a bounded continuous initial datum. The only exceptions are the two identities $u(x,0)=g(x)$ and, for $t>0$, $u$ equal to the infimum, which hold by definition.

## Why it matters

For a convex [[Superlinear-Growth|superlinear]] Lagrangian and a Lipschitz initial datum, the Hopf–Lax function is the value function of the associated variational problem ([[Hopf-Lax-Value-Function]]) and solves the Hamilton–Jacobi equation almost everywhere ([[Hopf-Lax-Ae-Solution]]).

## Proof idea

This is a definition.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed. (2010), §3.3.2, formula (21), which writes $\min$; the minimum is attained under the hypotheses of the theorems that use the definition ([[Hopf-Lax-Minimizer-Exists]]).

The infimum is Lean's infimum of a family of real numbers, which is $0$ for a family that is not bounded below. The theorems that use the definition assume that $L$ is convex and superlinear and that $g$ is Lipschitz, which makes the family bounded below, so this convention is never used there. For $t \le 0$, Evans defines $u$ only at $t = 0$, by the initial condition $u(x, 0) = g(x)$; the value for $t < 0$ is unused. The definitions were moved unchanged from `PDEBase.HamiltonJacobi.HopfLax` to `PDEBase.Spec.HamiltonJacobi.HopfLax` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.hopfLax`, in `PDEBase.Spec.HamiltonJacobi.HopfLax`

```lean
PDEBase.HamiltonJacobi.hopfLax {n : ℕ} (L g : EuclideanSpace ℝ (Fin n) → ℝ)
  (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
