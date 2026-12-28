---
type: "definition"
title: "Boundary value problems in the viscosity sense on the real line"
summary: "The notions of Definition E.1 and its state-constraint, Dirichlet and Neumann cases for functions on R, with the derivative deriv in place of the gradient."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution1D", "PDEBase.HamiltonJacobi.IsBoundaryViscositySupersolution1D", "PDEBase.HamiltonJacobi.IsBoundaryViscositySolution1D", "PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution1D", "PDEBase.HamiltonJacobi.IsDirichletViscositySolution1D", "PDEBase.HamiltonJacobi.IsNeumannViscositySolution1D"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $U \subseteq \mathbb{R}$, $F, B : \mathbb{R} \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and $u, g, \gamma : \mathbb{R} \to \mathbb{R}$, the six notions of [[Boundary-Viscosity-Solution]] and [[Boundary-Viscosity-Special-Problems]] are defined word for word on $\mathbb{R}$: test functions are $C^1$ functions $\varphi : \mathbb{R} \to \mathbb{R}$, their derivative $\varphi'(x_0)$ replaces the gradient, and the Neumann condition is $B(x, z, p) = p\,\gamma(x) - g(x)$.

## Why it matters

The examples of Appendix E are on intervals of $\mathbb{R}$, and these forms let them be stated without passing through $\mathbb{R}^1$. [[Boundary-Viscosity-One-Dimensional-Equivalence]] shows that they agree with Definition E.1 in dimension one.

## Behaviour

As for the definitions on $\mathbb{R}^n$. The derivative is Mathlib's `deriv`, which for a $C^1$ function is its derivative.

## Fidelity

Tran (2021), Definition E.1 (`appendix-boundary-value.tex`, lines 35–58) and its three cases (lines 76–90, 155–171, 239–256), in the case $n = 1$ that Examples E.2, E.4 and E.6 use. Moved unchanged into `PDEBase.Spec.HamiltonJacobi.BoundaryViscosity` on 11 December 2026 (`docs/SPEC_CHANGES.md`). The agreement with the $n$-dimensional definitions is [[Boundary-Viscosity-One-Dimensional-Equivalence]] for the solution notion; the differences from the book are those of [[Boundary-Viscosity-Solution]].

Vacuity check: satisfiable and not always true (the examples). The derivative is of $C^1$ test functions only.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution1D`, in `PDEBase.Spec.HamiltonJacobi.BoundaryViscosity`

```lean
PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution1D (U : Set ℝ) (F B : ℝ → ℝ → ℝ → ℝ)
  (u : ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
