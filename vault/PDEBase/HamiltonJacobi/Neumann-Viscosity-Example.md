---
type: "theorem"
title: "A Neumann problem whose boundary condition holds only in the viscosity sense"
summary: "u(x) = x + exp(-x) solves u + u' - x - 1 = 0 on (0, 1) with u'(0) = u'(1) = 0 in the viscosity sense, although u'(1) = 1 - 1/e is not 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.example_E6_deriv_one_ne_zero", "PDEBase.HamiltonJacobi.example_E6_isNeumannViscositySolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $u(x) = x + e^{-x}$.

1. $u'(1) \ne 0$.
2. $u$ is a Neumann viscosity solution ([[Boundary-Viscosity-Solution-One-Dimensional]], [[Boundary-Viscosity-Special-Problems]]) of $u + u' - x - 1 = 0$ on $(0, 1)$ with direction $\gamma(x) = 2x - 1$ and datum $g \equiv 0$, that is, of the problem with boundary operator $B(x, z, p) = p\,(2x - 1)$.

## Why it matters

It shows that a Neumann condition in the viscosity sense need not hold classically: here $u'(1) = 1 - e^{-1} > 0$.

## Proof idea

$u' = 1 - e^{-x}$, so $u + u' - x - 1 = 0$ classically in $(0, 1)$ and $u'(0) = 0$. At $0$, a strict extremum of $u - \varphi$ on $[0, 1]$ gives $\varphi'(0) \ge 0$ or $\varphi'(0) \le 0$, so $B = -\varphi'(0)$ has the needed sign. At $1$, a strict minimum of $u - \varphi$ forces $\varphi'(1) \ge u'(1) > 0$, so $B = \varphi'(1) > 0$ gives the supersolution test, and a strict maximum of $u - \varphi$ at $1$ on $[0, 1]$ forces $\varphi'(1) \le u'(1)$, so $F = u(1) + \varphi'(1) - 2 \le u(1) + u'(1) - 2 = 0$.

## Fidelity

Tran (2021), Example E.6, `appendix-boundary-value.tex`, lines 259–290. The book writes the boundary condition as $u'(0) = u'(1) = 0$; as a Neumann problem with $B(x, z, p) = p \cdot \gamma(x) - g(x)$ and the outer normal $\gamma$ ($\gamma(0) = -1$, $\gamma(1) = 1$), the Lean takes $\gamma(x) = 2x - 1$, which has those values at the boundary points; only those values enter. The notions are those on $\mathbb{R}$, which agree with Definition E.1 in dimension one ([[Boundary-Viscosity-One-Dimensional-Equivalence]]).

Vacuity check: concrete functions. Part 1 uses Mathlib's `deriv` of a differentiable function, its true derivative; the test-function derivatives in part 2 are of $C^1$ functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity`

**Lean:** `PDEBase.HamiltonJacobi.example_E6_deriv_one_ne_zero`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

```lean
PDEBase.HamiltonJacobi.example_E6_deriv_one_ne_zero : deriv (fun x => x + Real.exp (-x)) 1 ≠ 0
```

**Proof record:** [[Neumann-Viscosity-Example.proof]]

## Lean dependencies

- [[Boundary-Viscosity-Solution-One-Dimensional]]
<!-- generated:end -->
