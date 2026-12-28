---
type: "definition"
title: "Classical solution of the viscous cell problem"
summary: "u is C², Z^n-periodic, and solves H(x, Du) = εΔu + c at every point: the book's viscous approximation eq: cell 0 ep of the cell problem at P = 0."
tags: ["pde", "hamilton-jacobi", "weak-kam", "vanishing-viscosity"]
aliases: ["eq: cell 0 ep of Tran", "viscous cell problem"]
lean: ["PDEBase.HamiltonJacobi.IsViscousCellSolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and $\varepsilon, c \in \mathbb{R}$. A function $u : \mathbb{R}^n \to \mathbb{R}$ is a **classical solution of the viscous cell problem**
$$
H(x, Du(x)) = \varepsilon \Delta u(x) + c \qquad \text{in } \mathbb{R}^n
$$
if $u$ is $C^2$, $u$ is $\mathbb{Z}^n$-periodic in the sense of [[Smooth-Periodic-Function]], and the equation holds at every $x \in \mathbb{R}^n$, where $Du(x)$ is the gradient and $\Delta u(x) = \sum_{i=1}^n \partial_{ii} u(x)$ is the trace of the second derivative in the standard basis.

## Why it matters

It is the vanishing viscosity approximation of the cell problem at $P = 0$. Its solutions exist for a unique constant $c = \overline{H}^\varepsilon(0)$, which tends to $\overline{H}(0)$ ([[Viscous-Cell-Problem-Properties]]), and they carry the adjoint densities ([[Stationary-Adjoint-Density]]) from which the book builds Mather measures.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the equation `eq: cell 0 ep`, `chapter-weakkam.tex`, line 932, with unknowns $(u^\varepsilon, \overline{H}^\varepsilon(0)) \in C(\mathbb{T}^n) \times \mathbb{R}$ (lines 934–935).
2. Differences from the book:
   - The book's unknown is a $u^\varepsilon \in C(\mathbb{T}^n)$, and Theorem 7.22 then says it is smooth; it does not say in which sense a continuous function solves the second-order equation. The library takes classical $C^2$ solutions (the owner's decision 7 of 13 December 2026, recorded in finding `TRAN-THM-7-22-SOLUTION-NOTION`). The library has no second-order viscosity notion for the static problem.
   - Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$.
   - The level $c$ is a parameter; Theorem 7.22 says which $c$ admits solutions.
3. Regularity: the $C^2$ requirement makes the gradient and the second derivative the true ones, so Lean's value $0$ for the derivative of a non-differentiable function never enters.
4. Satisfiable: for $H(x, p) = \lvert p\rvert^2$, the function $u = 0$ with $c = 0$ is a solution for every $\varepsilon$; for the Hamiltonians of the targets, existence is part (i) of [[Viscous-Cell-Problem-Properties]].
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsViscousCellSolution`, in `PDEBase.Spec.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.IsViscousCellSolution {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε c : ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
