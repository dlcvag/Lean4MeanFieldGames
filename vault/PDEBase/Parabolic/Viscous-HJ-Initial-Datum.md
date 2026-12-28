---
type: "definition"
title: "Initial datum of class C² with bounded derivatives"
summary: "u₀ : ℝⁿ → ℝ is C², and u₀, Du₀ and D²u₀ are bounded by A0, A1 and A2: the initial data of the viscous Cauchy problem in Chapter 1 of Tran's book."
tags: ["pde", "parabolic", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Parabolic.InitialDatum", "PDEBase.Parabolic.InitialDatum.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $u_0 : \mathbb{R}^n \to \mathbb{R}$ ([[Bounded-Hamiltonian]] for the notation $\mathbb{R}^n$) and $A_0, A_1, A_2 \in \mathbb{R}$. Then $u_0$ is an **initial datum with bounds $A_0, A_1, A_2$** if $u_0$ is $C^2$ and, for every $y \in \mathbb{R}^n$,
$$
\lvert u_0(y) \rvert \le A_0, \qquad \lVert Du_0(y) \rVert \le A_1, \qquad \lVert D^2 u_0(y) \rVert \le A_2,
$$
with the operator norms of the first and second Fréchet derivatives.

## Why it matters

It is the hypothesis on the initial datum of the viscous Cauchy problem $u_t + H(x, Du) = \varepsilon \Delta u$, $u(\cdot, 0) = u_0$, for which the library constructs the classical solution: [[Viscous-HJ-Bernstein-Gradient-Bound]] (Theorem 1.25) and [[Vanishing-Viscosity-Cauchy-Existence]] (Theorem 1.13). The constants enter the bound of Theorem 1.25.

## Behaviour

Any $C^2$ function that is bounded with bounded first and second derivatives satisfies it with suitable constants, for example $u_0(y) = \sin y_1$ with $A_0 = A_1 = A_2 = 1$. It forces $A_0, A_1, A_2 \ge 0$ (`InitialDatum.nonneg`). The derivatives are those of a $C^2$ function, so none is a junk value.

## Fidelity

In Lean the condition is `InitialDatum u₀ A0 A1 A2`. Tran (2021), the hypothesis `Lec7-u-0` (`chapter1-HJ.tex`, lines 1283–1285): $u_0 \in C^2(\mathbb{R}^n)$ and $\lVert u_0 \rVert_{C^2(\mathbb{R}^n)} < \infty$. The Lean names the bounds of the three terms of the $C^2$ norm, which is the same condition. It was moved unchanged from `PDEBase.Parabolic.ViscousHJLocalSpace` to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.InitialDatum`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.InitialDatum {n : ℕ} (u₀ : PDEBase.Parabolic.Eucl n → ℝ) (A0 A1 A2 : ℝ) : Prop
```

## Lean dependencies

- [[Bounded-Hamiltonian]]
<!-- generated:end -->
