---
type: "definition"
title: "Viscosity solution of a static first-order equation (differential form)"
summary: "Both viscosity test inequalities on Ω with differentials relative to Ω: u is a static viscosity subsolution and supersolution on Ω."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsStaticViscositySolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^n$, let $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, and let $u : \mathbb{R}^n \to \mathbb{R}$. The function $u$ is a **viscosity solution** of $F(x, u(x), Du(x)) = 0$ in $\Omega$ if it is both a [[Static-Viscosity-Subsolution|viscosity subsolution]] and a [[Static-Viscosity-Supersolution|viscosity supersolution]] in $\Omega$. That is,
$$
F(x, u(x), p) \le 0 \ \ \forall p \in D^+_\Omega u(x), \qquad F(x, u(x), q) \ge 0 \ \ \forall q \in D^-_\Omega u(x), \qquad \text{for every } x \in \Omega,
$$
with the Fréchet differentials taken relative to $\Omega$. For $\Omega$ open they are the ambient differentials, and for continuous $u$ this is Tran's viscosity solution.
This is the static counterpart of [[Viscosity-Solution]].

## Why it matters

It is the notion of weak solution used throughout the stationary theory of first-order equations, for which solutions need not be differentiable. At points of differentiability the equation holds classically ([[Static-Viscosity-Solution-Consistency]]), and every classical $C^1$ solution is a viscosity solution ([[Static-Classical-Solution-Is-Viscosity-Solution]]).

## Behaviour

At a point where both differentials are empty nothing is required, but for continuous $u$ on an open set the points where one of them is nonempty are dense ([[Frechet-Differentials-Dense]]), so the definition is not empty of content. Example: for $n = 1$ and $F(x, r, p) = p^2 - 1$, the function $u(y) = -\lvert y \rvert$ is a solution on $\mathbb{R}$: for $x \ne 0$ both differentials equal the single slope $\mp 1$ and $F = 0$, at $0$ the subdifferential is empty and the superdifferential $[-1, 1]$ gives $p^2 - 1 \le 0$. The function $\lvert y \rvert$ is not a solution of this equation, because at $0$ the subdifferential contains $p = 0$ and $F = -1 < 0$.

## Fidelity

Tran (2021), Definition 1.9, `chapter1-HJ.tex`, lines 485–486. The book says $u$ is a viscosity solution if it is both a subsolution and a supersolution. Differences are those of [[Static-Viscosity-Subsolution]] and [[Static-Viscosity-Supersolution]]:

- Tran's notion is the case of continuous $u$ on open $\Omega$, where `isStaticViscositySolution_iff_of_isOpen` restates the predicate with the ambient differentials (owner's ruling R13 of 4 December 2026, `pending_decisions.md`, `docs/SPEC_CHANGES.md`).
- The predicate does not include the book's standing assumptions that $u \in C(\Omega)$ and $F$ is continuous, or that $\Omega$ is open: these are hypotheses of the theorems that need them (ruling R13, part 2). It uses total functions on $\mathbb{R}^n$, of which only the values on $\Omega$ enter.
- **Extension beyond Tran, disclosed.** For $\Omega$ not open, both tests are also imposed at the points of $\Omega$ on its boundary, with differentials relative to $\Omega$, a one-sided condition that Tran does not consider.

Vacuity check: satisfiable by the example above and by any $C^1$ classical solution on an open set, and not always true. No derivative, integral, infimum, supremum or division occurs in the statement itself.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsStaticViscositySolution`, in `PDEBase.Spec.HamiltonJacobi.StaticViscosity`

```lean
PDEBase.HamiltonJacobi.IsStaticViscositySolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
