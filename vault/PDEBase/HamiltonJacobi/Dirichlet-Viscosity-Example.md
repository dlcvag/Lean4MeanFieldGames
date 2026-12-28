---
type: "theorem"
title: "A Dirichlet problem with no classical solution"
summary: "The problem u' - 1 = 0 in (0, 1), u(0) = u(1) = 0 has no classical solution, but u(x) = x is a viscosity solution with the boundary condition in the viscosity sense."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.example_E4_no_classical_solution", "PDEBase.HamiltonJacobi.example_E4_id_isDirichletViscositySolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

1. There is no function $u : \mathbb{R} \to \mathbb{R}$, continuous on $[0, 1]$ and differentiable on $(0, 1)$, with $u'(x) - 1 = 0$ for $x \in (0, 1)$ and $u(0) = u(1) = 0$.
2. $u(x) = x$ is a Dirichlet viscosity solution of $u' - 1 = 0$ on $(0, 1)$ with datum $g \equiv 0$ ([[Boundary-Viscosity-Solution-One-Dimensional]], [[Boundary-Viscosity-Special-Problems]]).

## Why it matters

It shows that in the viscosity sense a Dirichlet condition need not hold: here $u(1) = 1 \ne 0$.

## Proof idea

(1) By the mean value theorem $u(1) - u(0) = 1$. (2) Inside, $u$ is classical. At $0$ the condition $u = g$ holds, so $\min\{F, B\} \le 0 \le \max\{F, B\}$ there. At $1$, $B = u(1) - 0 = 1 > 0$ gives the supersolution test, and a strict maximum of $u - \varphi$ at $1$ on $[0, 1]$ forces $\varphi'(1) \le 1$, so $F = \varphi'(1) - 1 \le 0$.

## Fidelity

Tran (2021), Example E.4, `appendix-boundary-value.tex`, lines 174–201. Part 1 states "classical solution" as continuity on $[0, 1]$ and differentiability with $u' = 1$ on $(0, 1)$, which is the weakest reading and so the strongest nonexistence statement. The notions are those on $\mathbb{R}$, which agree with Definition E.1 in dimension one ([[Boundary-Viscosity-One-Dimensional-Equivalence]]).

Vacuity check: part 1 is a nonexistence statement whose hypotheses include differentiability, so Mathlib's `deriv` is the true derivative there; part 2 concerns a concrete function and $C^1$ test functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity`

**Lean:** `PDEBase.HamiltonJacobi.example_E4_no_classical_solution`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

```lean
PDEBase.HamiltonJacobi.example_E4_no_classical_solution :
  ¬∃ u,
      ContinuousOn u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo 0 1, DifferentiableAt ℝ u x ∧ deriv u x - 1 = 0) ∧ u 0 = 0 ∧ u 1 = 0
```

**Proof record:** [[Dirichlet-Viscosity-Example.proof]]

## Lean dependencies

- [[Boundary-Viscosity-Solution-One-Dimensional]]
<!-- generated:end -->
