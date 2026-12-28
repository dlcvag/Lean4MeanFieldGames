---
type: "definition"
title: "Viscosity solution of a boundary value problem"
summary: "u is a viscosity subsolution of F = 0 in U, B = 0 on the boundary if at a strict maximum x0 of u - phi on the closure of U, F <= 0 when x0 is in U and min(F, B) <= 0 when x0 is on the boundary; supersolutions and solutions likewise."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution", "PDEBase.HamiltonJacobi.IsBoundaryViscositySupersolution", "PDEBase.HamiltonJacobi.IsBoundaryViscositySolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $U \subseteq \mathbb{R}^n$, $F, B : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ and $u : \mathbb{R}^n \to \mathbb{R}$. Consider the problem $F(x, u, Du) = 0$ in $U$, $B(x, u, Du) = 0$ on $\partial U$.

1. $u$ is a **viscosity subsolution** if for every $C^1$ function $\varphi : \mathbb{R}^n \to \mathbb{R}$ and every $x_0 \in \overline U$ such that $u - \varphi$ has a strict maximum on $\overline U$ at $x_0$: $F(x_0, u(x_0), D\varphi(x_0)) \le 0$ if $x_0 \in U$, and $\min\{F(x_0, u(x_0), D\varphi(x_0)), B(x_0, u(x_0), D\varphi(x_0))\} \le 0$ if $x_0 \in \partial U$.
2. $u$ is a **viscosity supersolution** if for every $C^1$ function $\varphi$ and every $x_0 \in \overline U$ such that $u - \varphi$ has a strict minimum on $\overline U$ at $x_0$: $F(x_0, u(x_0), D\varphi(x_0)) \ge 0$ if $x_0 \in U$, and $\max\{F, B\}(x_0, u(x_0), D\varphi(x_0)) \ge 0$ if $x_0 \in \partial U$.
3. $u$ is a **viscosity solution** if it is both.

Here a strict maximum on $\overline U$ at $x_0$ means $u(y) - \varphi(y) < u(x_0) - \varphi(x_0)$ for every $y \in \overline U$ other than $x_0$, and $\partial U$ is the topological boundary.

## Why it matters

It is the general notion of boundary conditions in the viscosity sense, which covers the state-constraint, Dirichlet and Neumann problems ([[Boundary-Viscosity-Special-Problems]]) and is what the vanishing viscosity limit produces. Its boundary conditions need not hold classically ([[Dirichlet-Viscosity-Example]], [[Neumann-Viscosity-Example]]).

## Behaviour

Only the values of $u$ on $\overline U$, of $\varphi$ near $\overline U$, and of $F$ and $B$ at points of $U$ and $\partial U$ enter. At a boundary point the test asks only one of the two inequalities, so a boundary condition in this sense is weaker than the classical one. For $U = \mathbb{R}^n$ the boundary is empty and the definition is that of a viscosity solution with strict global extrema, which for continuous $u$ is equivalent to Definition 1.5.

## Fidelity

Tran (2021), Definition E.1, `appendix-boundary-value.tex`, lines 35–58. The definitions were moved unchanged from `PDEBase.HamiltonJacobi.BoundaryViscosity` to `PDEBase.Spec.HamiltonJacobi.BoundaryViscosity` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Differences:

- The book takes $U$ open, bounded, with smooth boundary, $u \in C(\overline U)$, and $F$, $B$ continuous on $\overline U \times \mathbb{R} \times \mathbb{R}^n$ and $\partial U \times \mathbb{R} \times \mathbb{R}^n$. The Lean predicate takes any set $U$ and any functions; those conditions belong to the theorems that need them. For $U$ not open a point of $U$ may also lie on $\partial U$, and then both tests apply.
- The book's test functions are $\varphi \in C^1(\overline U)$; the Lean's are $C^1$ on $\mathbb{R}^n$. For a bounded smooth domain every $C^1(\overline U)$ function is the restriction of a $C^1$ function on $\mathbb{R}^n$, and only values on $\overline U$ and the gradient there matter, so the two agree there. $D\varphi(x_0)$ is Mathlib's `gradient φ x₀`, which for a $C^1$ function is its gradient, so no junk value arises.
- The extremum is strict on $\overline U$, as in the book.

Vacuity check: satisfiable (on $U = (0, 1)$, see [[Dirichlet-Viscosity-Example]]) and not always true ([[State-Constraint-Example]] gives a function that fails it). The derivative is of $C^1$ test functions only.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution`, in `PDEBase.Spec.HamiltonJacobi.BoundaryViscosity`

```lean
PDEBase.HamiltonJacobi.IsBoundaryViscositySubsolution {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
  (F B : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
