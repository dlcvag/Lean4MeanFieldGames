---
type: "theorem"
title: "A state-constraint problem on (-1, 1)"
summary: "For u + |u' - 1| - 1 on (-1, 1), v = 0 solves the equation classically inside but is not a state-constraint viscosity solution, while u(x) = exp(x - 1) is one."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.example_E2_zero_solves_interior", "PDEBase.HamiltonJacobi.example_E2_zero_not_stateConstraint", "PDEBase.HamiltonJacobi.example_E2_exp_isStateConstraint"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $U = (-1, 1)$ and $F(x, z, p) = z + |p - 1| - 1$. Then:

1. $v \equiv 0$ satisfies $v(x) + |v'(x) - 1| - 1 = 0$ for every $x \in (-1, 1)$;
2. $v \equiv 0$ is not a state-constraint viscosity solution of $F = 0$ on $U$ ([[Boundary-Viscosity-Solution-One-Dimensional]], [[Boundary-Viscosity-Special-Problems]]);
3. $u(x) = e^{x - 1}$ is a state-constraint viscosity solution of $F = 0$ on $U$.

## Why it matters

It shows that the state-constraint boundary condition selects a solution: a classical solution in the interior may fail it.

## Proof idea

(1) is immediate. (2) With $\varphi(x) = x - 1$, $v - \varphi = 1 - x$ has a strict minimum on $[-1, 1]$ at $1$, but $v(1) + |\varphi'(1) - 1| - 1 = -1 < 0$. (3) In $(-1, 1)$, $u$ is $C^1$ with $u' = u$, and at an interior extremum the test function's derivative is $u'(x_0)$, where $F = u + |u - 1| - 1 = 0$ since $u \le 1$. At $x_0 = 1$, a strict minimum of $u - \varphi$ on $[-1, 1]$ forces $\varphi'(1) \ge u'(1) = 1$, so $F = \varphi'(1) - 1 \ge 0$; at $x_0 = -1$ it forces $\varphi'(-1) \le u'(-1) = e^{-2}$, so $F = e^{-2} + 1 - \varphi'(-1) - 1 \ge 0$.

## Fidelity

Tran (2021), Example E.2, `appendix-boundary-value.tex`, lines 92–128. The book checks the boundary condition at $x_0 = 1$ and says the check at $-1$ is similar; the Lean checks both. The book also says that $u$ is the unique viscosity solution, without proof; that is not claimed here. The notions are those on $\mathbb{R}$, which agree with Definition E.1 in dimension one ([[Boundary-Viscosity-One-Dimensional-Equivalence]]).

Vacuity check: concrete functions, so no hypothesis can be vacuous. Part 1 uses Mathlib's `deriv` of the constant function, which is $0$, its true derivative; the test-function derivatives in parts 2 and 3 are of $C^1$ functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity`

**Lean:** `PDEBase.HamiltonJacobi.example_E2_zero_solves_interior`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

```lean
PDEBase.HamiltonJacobi.example_E2_zero_solves_interior (x : ℝ) :
  x ∈ Set.Ioo (-1) 1 → 0 + |deriv (fun x => 0) x - 1| - 1 = 0
```

**Proof record:** [[State-Constraint-Example.proof]]

## Lean dependencies

- [[Boundary-Viscosity-Solution-One-Dimensional]]
<!-- generated:end -->
