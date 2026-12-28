---
type: "theorem"
title: "A classical C¹ solution of a static equation is a viscosity solution"
summary: "If Ω is open and u is C¹ on Ω with F(x,u,∇u) ≤ 0 (resp. ≥ 0, = 0) on Ω, then u is a static viscosity subsolution (resp. supersolution, solution) on Ω."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_contDiffOn", "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_contDiffOn", "PDEBase.HamiltonJacobi.isStaticViscositySolution_of_contDiffOn"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscosity"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^n$ be open, $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ any function, and $u : \mathbb{R}^n \to \mathbb{R}$ continuously differentiable on $\Omega$ (of class $C^1$ on the open set $\Omega$). Then:
1. If $F(x, u(x), \nabla u(x)) \le 0$ for all $x \in \Omega$, then $u$ is a [[Static-Viscosity-Subsolution]] on $\Omega$.
2. If $F(x, u(x), \nabla u(x)) \ge 0$ for all $x \in \Omega$, then $u$ is a [[Static-Viscosity-Supersolution]] on $\Omega$.
3. If $F(x, u(x), \nabla u(x)) = 0$ for all $x \in \Omega$, then $u$ is a [[Static-Viscosity-Solution]] on $\Omega$.

No continuity of $F$ is assumed.

## Why it matters

It shows the viscosity notion is consistent with the classical one in this direction, so the class of viscosity solutions contains all classical solutions. See also [[Classical-Solution-Is-Viscosity-Solution]] for the time-dependent case.

## Proof idea

Since $u$ is $C^1$ on the open set $\Omega$, it is differentiable at each $x \in \Omega$, so $D^+u(x) = D^-u(x) = \{\nabla u(x)\}$ ([[Frechet-Differentials-Differentiability]]). Any $p$ in either differential equals $\nabla u(x)$, and the classical inequality or equation gives the required one. The solution case combines items 1 and 2 with the two halves of the equation.

## Fidelity

The book does not state this direction as a numbered item. It is the converse of Exercise 1.4(b) (`chapter1-HJ.tex`, lines 570–574), which asks that a $C^1$ viscosity solution be a classical solution (that direction is [[Static-Viscosity-Solution-Consistency]]), and it follows from Tran (2021), Proposition 1.10(c), lines 497–498, as the Lean docstring says, together with Definition 1.9, lines 475–486. Differences:

- The Lean states $C^1$ on $\Omega$ for $u : \mathbb{R}^n \to \mathbb{R}$ and does not assume $F$ continuous, whereas the book's setting for Definition 1.9 has $u \in C(\Omega)$ and $F$ continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^n$. Dropping continuity of $F$ only makes the statement more general.
- Openness of $\Omega$ is assumed, as in the book.
- The result is split into three declarations.

Vacuity check: the hypotheses are satisfiable, for example $\Omega = \mathbb{R}^n$, $u(x) = \lVert x \rVert^2/2$ and $F(x, r, p) = \lVert p \rVert^2 - \lVert x \rVert^2$, for which the equality holds. The gradient $\nabla u(x)$ is not a junk value since $u$ is differentiable at each point of the open set $\Omega$ (by $C^1$ on $\Omega$). No integral, infimum, supremum or division occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscosity`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosity`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_contDiffOn {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
  (hpde : ∀ x ∈ Ω, F x (u x) (gradient u x) ≤ 0) :
  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Ω F u
```

**Proof record:** [[Static-Classical-Solution-Is-Viscosity-Solution.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
