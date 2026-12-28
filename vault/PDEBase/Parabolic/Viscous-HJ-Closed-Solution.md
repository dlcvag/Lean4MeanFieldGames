---
type: "definition"
title: "Classical solution of the viscous Hamilton–Jacobi equation, bounded with two derivatives up to t = 0"
summary: "u solves u_t + λu + H(x, Du) = εΔu classically on ℝⁿ × (0, T), is of the class of classical regularity, and u, Du, D²u are continuous and bounded on ℝⁿ × [0, T]."
tags: ["pde", "parabolic", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Parabolic.dx1", "PDEBase.Parabolic.dx2", "PDEBase.Parabolic.IsClosedHJSolution", "PDEBase.Parabolic.IsClosedHJSolution.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

For $w : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$, $x \in \mathbb{R}^n$ and $t \in \mathbb{R}$, $Dw(x, t)$ is the Fréchet derivative at $x$ of the slice $y \mapsto w(y, t)$ if the slice is differentiable at $x$, and $0$ otherwise; $D^2w(x, t)$ is likewise the derivative at $x$ of $y \mapsto Dw(y, t)$ if that map is differentiable at $x$, and $0$ otherwise. (This is the convention of Lean's Fréchet derivative; for a solution as below both are genuine derivatives at every point of $\mathbb{R}^n \times [0, T]$, by item 2.)

Let $\varepsilon, \lambda, T, A_0, A_1, A_2 \in \mathbb{R}$, let $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$ ([[Bounded-Hamiltonian]] for the notation) and $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$. Then $u$ is a **closed solution** of $u_t + \lambda u + H(x, Du) = \varepsilon\Delta u$ on $\mathbb{R}^n \times [0, T]$ with bounds $A_0, A_1, A_2$ if:

1. $u$ has [[Heat-Regular-Function|classical regularity]] on $\mathbb{R}^n \times [0, T]$;
2. for each $t \in [0, T]$, $u(\cdot, t)$ is $C^2$;
3. for every $x \in \mathbb{R}^n$ and $t \in (0, T)$,
$$
u_t(x, t) - \varepsilon \sum_{i=1}^n \partial_{x_i x_i} u(x, t) + \lambda u(x, t) + H\bigl(x, \nabla_x u(x, t)\bigr) = 0,
$$
where $u_t$ is the derivative of $s \mapsto u(x, s)$ at $t$, the sum is the Laplacian of $u(\cdot, t)$ at $x$ and $\nabla_x u$ is the gradient vector of $u(\cdot, t)$;
4. $Du$ and $D^2u$ are continuous on $\mathbb{R}^n \times [0, T]$;
5. $\lvert u \rvert \le A_0$, $\lVert Du \rVert \le A_1$ and $\lVert D^2u \rVert \le A_2$ on $\mathbb{R}^n \times [0, T]$.

## Why it matters

It is the class in which the library proves local and global existence for the viscous Cauchy problem, through Duhamel's formula, which needs $Du$ and $D^2u$ bounded and continuous up to $t = 0$. A [[Viscous-HJ-Global-Solution]] is a closed solution on every $[0, T]$, and that is the solution of Theorem 1.25 ([[Viscous-HJ-Bernstein-Gradient-Bound]]).

## Behaviour

For $H = 0$, $\lambda = 0$ and $\varepsilon \ge 0$, $u(x, t) = e^{-\varepsilon t}\sin x_1$ is a closed solution on every $[0, T]$, $T \ge 0$, with $A_0 = A_1 = A_2 = 1$; for $\varepsilon < 0$ the same $u$ solves the equation but needs $A_0 = A_1 = A_2 = e^{-\varepsilon T}$. For $\lambda = 0$ and $H(x, p) = c$ constant, $u(x, t) = -ct$ is one on $[0, T]$, $T \ge 0$, with $A_0 = \lvert c \rvert T$ and $A_1 = A_2 = 0$; for $\lambda \ne 0$ it is not a solution, and the solution with datum $0$ is $u(x, t) = -(c/\lambda)(1 - e^{-\lambda t})$. The zero function is a closed solution for $H = 0$, any $\varepsilon, \lambda, T$ and $A_0 = A_1 = A_2 = 0$. The derivatives in item 3 are true derivatives, by items 1 and 2 (the time derivative at $t \in (0, T)$ exists since $u(x, \cdot)$ is $C^1$ on $(0, T]$), so the equation is not satisfied by junk values.

## Fidelity

In Lean, $Dw(x, t)$ and $D^2w(x, t)$ are `dx1 w x t` and `dx2 w x t`, and the class is `IsClosedHJSolution ε λ H T u A0 A1 A2`. Tran (2021), the viscous Cauchy problem `Lec7-Cvarepsilon` (`chapter1-HJ.tex`, lines 1266–1271), whose solution the book calls "smooth enough" with bounded gradient (line 1295), with the zeroth-order term $\lambda u$ that the owner added on 7 December 2026 (section 16 of `docs/TRAN2021_PLAN.md`; $\lambda = 0$ is the book's equation, and Theorem 1.25 uses $\lambda = 0$). The book doesn't name a regularity class; this one asks for $C^2$ in $x$ up to $t = 0$ with bounded $u$, $Du$, $D^2u$, which is what the construction gives for a $C^2$ datum. The equation is required on the open interval $(0, T)$; continuity of $u_t$ up to $t = T$ comes from item 1. The three definitions were moved unchanged, `dx1` and `dx2` from `PDEBase.Parabolic.ViscousHJLocalSpace` and `IsClosedHJSolution` from `PDEBase.Parabolic.ViscousHJRegularityHJ`, to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.dx1`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.dx1 {n : ℕ} (w : PDEBase.Parabolic.Eucl n × ℝ → ℝ) (x : PDEBase.Parabolic.Eucl n)
  (t : ℝ) : PDEBase.Parabolic.Eucl n →L[ℝ] ℝ
```

## Lean dependencies

- [[Bounded-Hamiltonian]]
- [[Heat-Regular-Function]]
<!-- generated:end -->
