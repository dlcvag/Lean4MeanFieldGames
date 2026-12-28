---
type: "definition"
title: "Global classical solution of the viscous Hamilton–Jacobi Cauchy problem"
summary: "u(·, 0) = u₀, and for every T > 0, u is a classical solution of u_t + λu + H(x, Du) = εΔu on ℝⁿ × [0, T] with u, Du, D²u continuous and bounded there."
tags: ["pde", "parabolic", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Parabolic.IsGlobalHJSolution", "PDEBase.Parabolic.IsGlobalHJSolution.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $\varepsilon, \lambda \in \mathbb{R}$, $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$, $u_0 : \mathbb{R}^n \to \mathbb{R}$ and $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$. Then $u$ is a **global classical solution** of $u_t + \lambda u + H(x, Du) = \varepsilon\Delta u$ with datum $u_0$ if

1. $u(x, 0) = u_0(x)$ for every $x \in \mathbb{R}^n$, and
2. for every $T > 0$ there are $A_0, A_1, A_2$ such that $u$ is a [[Viscous-HJ-Closed-Solution|closed solution]] of $u_t + \lambda u + H(x, Du) = \varepsilon \Delta u$ on $\mathbb{R}^n \times [0, T]$ with the bounds $A_0, A_1, A_2$.

The bounds may depend on $T$. Only the values of $u$ for $t \ge 0$ matter. Here $\mathbb{R}^n$ is the Euclidean space fixed in [[Bounded-Hamiltonian]].

## Why it matters

It is the solution of the Cauchy problem $u_t + H(x, Du) = \varepsilon \Delta u$ in $\mathbb{R}^n \times (0, \infty)$, $u(\cdot, 0) = u_0$, that the library constructs and that Theorem 1.25 bounds ([[Viscous-HJ-Bernstein-Gradient-Bound]]), and the family of viscous solutions in Theorem 1.13 ([[Vanishing-Viscosity-Cauchy-Existence]]).

## Behaviour

For $H = 0$, $\lambda = 0$ and $u_0(x) = \sin x_1$, $u(x, t) = e^{-\varepsilon t}\sin x_1$ is a global solution. For $H$ constant equal to $c$ and $u_0 = 0$, $u(x, t) = -ct$ is one, with $A_0 = \lvert c\rvert T$ growing with $T$, which the definition allows. Only qualitative bounds are asked for on each $[0, T]$; the bounds independent of $T$ and $\varepsilon$ are the content of Theorem 1.25.

## Fidelity

In Lean the class is `IsGlobalHJSolution ε λ H u₀ u`. Tran (2021), the viscous Cauchy problem `Lec7-Cvarepsilon` (`chapter1-HJ.tex`, lines 1266–1271) and its "unique solution $u^\varepsilon$ which is smooth enough and its gradient is bounded" (line 1295), with the term $\lambda u$ of the owner's decision of 7 December 2026 (section 16 of `docs/TRAN2021_PLAN.md`; the book's equation is $\lambda = 0$). The book's solution is smooth; here it is $C^2$ in $x$ and $C^1$ in $t$, with $u$, $Du$, $D^2u$ bounded on each $\mathbb{R}^n \times [0, T]$; the bound on the gradient may depend on $T$ in this definition. It was moved unchanged from `PDEBase.Parabolic.ViscousHJCauchyGlobal` to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.IsGlobalHJSolution`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.IsGlobalHJSolution {n : ℕ} (ε lam : ℝ)
  (H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ) (u₀ : PDEBase.Parabolic.Eucl n → ℝ)
  (u : PDEBase.Parabolic.Eucl n × ℝ → ℝ) : Prop
```

## Lean dependencies

- [[Bounded-Hamiltonian]]
- [[Viscous-HJ-Closed-Solution]]
<!-- generated:end -->
