---
type: "definition"
title: "State-constraint, Dirichlet and Neumann problems in the viscosity sense"
summary: "The state-constraint problem asks F <= 0 in U and F >= 0 on the closure of U; the Dirichlet and Neumann problems are boundary value problems with B = u - g and B = Du . gamma - g."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution", "PDEBase.HamiltonJacobi.IsDirichletViscositySolution", "PDEBase.HamiltonJacobi.IsNeumannViscositySolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $U \subseteq \mathbb{R}^n$, $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ and $u : \mathbb{R}^n \to \mathbb{R}$.

1. $u$ is a **state-constraint viscosity solution** if (a) for every $C^1$ function $\varphi$ on $\mathbb{R}^n$ and every $x_0 \in U$ at which $u - \varphi$ has a strict maximum on $\overline U$, $F(x_0, u(x_0), D\varphi(x_0)) \le 0$; and (b) $u$ is a viscosity supersolution, in the sense of [[Boundary-Viscosity-Solution]], of the problem with $B = F$, that is, $F \ge 0$ on $\overline U$ in the viscosity sense.
2. For $g : \mathbb{R}^n \to \mathbb{R}$, $u$ is a **Dirichlet viscosity solution** with datum $g$ if it is a viscosity solution of the boundary value problem with $B(x, z, p) = z - g(x)$.
3. For $\gamma : \mathbb{R}^n \to \mathbb{R}^n$ and $g : \mathbb{R}^n \to \mathbb{R}$, $u$ is a **Neumann viscosity solution** with direction $\gamma$ and datum $g$ if it is a viscosity solution of the boundary value problem with $B(x, z, p) = p \cdot \gamma(x) - g(x)$.

## Why it matters

These are the three classical boundary conditions for first-order equations, in the form in which they are stable under limits. The state-constraint problem is the one solved by the value function of an optimal control problem whose trajectories must stay in $\overline U$.

## Behaviour

The state-constraint condition asks the subsolution test only inside $U$, and the supersolution test everywhere on $\overline U$; at a boundary point the supersolution test is $\max\{F, F\} = F \ge 0$. The Dirichlet condition $u = g$ and the Neumann condition $Du \cdot \gamma = g$ may fail classically at boundary points ([[Dirichlet-Viscosity-Example]], [[Neumann-Viscosity-Example]]).

## Fidelity

Tran (2021), Appendix E: state-constraint problems, `appendix-boundary-value.tex`, lines 76–90; Dirichlet problems, lines 155–171; Neumann problems, lines 239–256. Moved unchanged into `PDEBase.Spec.HamiltonJacobi.BoundaryViscosity` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Differences: those of [[Boundary-Viscosity-Solution]] (any set $U$, any functions, test functions $C^1$ on $\mathbb{R}^n$). The book's Neumann direction satisfies $n(x) \cdot \gamma(x) > 0$ on $\partial U$, for $n$ the outer normal, and $g \in C(\partial U)$; the Lean takes any $\gamma$ and $g$, and those conditions belong to the theorems. The book writes the state-constraint problem as $F \le 0$ in $U$ and $F \ge 0$ on $\overline U$; the Lean's part (a) is that subsolution test at interior points, with the strict maximum taken on $\overline U$ as in Definition E.1.

Vacuity check: each is satisfiable ([[State-Constraint-Example]], [[Dirichlet-Viscosity-Example]], [[Neumann-Viscosity-Example]]) and the first is not always true (the same example). The derivative is of $C^1$ test functions only.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution`, in `PDEBase.Spec.HamiltonJacobi.BoundaryViscosity`

```lean
PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution {n : ℕ}
  (U : Set (EuclideanSpace ℝ (Fin n)))
  (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
