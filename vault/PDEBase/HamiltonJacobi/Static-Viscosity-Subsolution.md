---
type: "definition"
title: "Viscosity subsolution of a static first-order equation (differential form)"
summary: "The viscosity subsolution test inequality on Ω with differentials relative to Ω: F(x,u(x),p) ≤ 0 for every x in Ω and every Fréchet supergradient p of u at x relative to Ω."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsStaticViscositySubsolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^n$, let $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, and let $u : \mathbb{R}^n \to \mathbb{R}$. The predicate is the viscosity subsolution test inequality on $\Omega$ with differentials relative to $\Omega$: $u$ satisfies it for $F(x, u(x), Du(x)) = 0$ in $\Omega$ if
$$
F(x, u(x), p) \le 0 \qquad \text{for every } x \in \Omega \text{ and every } p \in D^+_\Omega u(x),
$$
where $p \in D^+_\Omega u(x)$ means that for every $\varepsilon > 0$, $u(y) \le u(x) + p \cdot (y - x) + \varepsilon \lvert y - x \rvert$ for all $y \in \Omega$ close enough to $x$. For $\Omega$ open, $D^+_\Omega u(x)$ is the [[Frechet-Superdifferential]] $D^+u(x)$, and for continuous $u$ this is Tran's viscosity subsolution. The other half is [[Static-Viscosity-Supersolution]], and both together give [[Static-Viscosity-Solution]]. This is the static counterpart of [[Viscosity-Subsolution]].

## Why it matters

It extends the notion of a subsolution (a function with $F \le 0$) to functions that are not differentiable, by testing at the generalized gradients from above. It is the form used for comparison and uniqueness arguments in the stationary theory, and [[Frechet-Differentials-Touching]] shows it is equivalent to testing against $C^1$ functions that touch $u$ from above.

## Behaviour

The predicate does not require $u$ continuous, $F$ continuous or $\Omega$ open, and it depends only on the values of $u$ on $\Omega$. At a point where $D^+u(x)$ is empty nothing is asked, which is the intended behaviour at convex kinks. At a point $x$ in the interior of $\Omega$ where $u$ is differentiable, $D^+_\Omega u(x) = \{\nabla u(x)\}$ and the test reduces to $F(x, u(x), \nabla u(x)) \le 0$ ([[Static-Viscosity-Solution-Consistency]]). At a point of $\Omega$ on its boundary this fails: the relative superdifferential can be larger than $\{\nabla u(x)\}$ (for $u(y) = y$ on $\Omega = [0, \infty)$ it is $[1, \infty)$ at $0$), so the test asks more. Example: for $n = 1$, $F(x, r, p) = p^2 - 1$ and $u(y) = -\lvert y \rvert$: at $x \ne 0$ the only $p$ is $\pm 1$ and $F = 0$, and at $0$ the superdifferential is $[-1, 1]$ where $p^2 - 1 \le 0$, so $u$ is a subsolution on $\mathbb{R}$. The function $u(y) = \lvert y \rvert$ is also a subsolution of the same equation, because $D^+u(0) = \emptyset$ and at $x \ne 0$ the value is $0$.

## Fidelity

Tran (2021), Definition 1.9, `chapter1-HJ.tex`, lines 475–480 (inequality (subsolution_viscosity)), with the superdifferential of Definition 1.7 (lines 392–399). The relative superdifferential is `PDEBase.HamiltonJacobi.frechetSuperdiffWithin`, in the same `Spec/` file. Differences:

- Tran's notion is the case of continuous $u$ on open $\Omega$. There $\Omega$ is a neighbourhood of each of its points, the relative and ambient superdifferentials agree, and the predicate is exactly Tran's test inequality: `isStaticViscositySubsolution_iff_of_isOpen` (in `PDEBase.HamiltonJacobi.StaticViscosity`) restates it with the ambient `AnalysisBase.Convex.frechetSuperdiff`. This follows the owner's ruling R13 of 4 December 2026 (`pending_decisions.md`, `docs/SPEC_CHANGES.md`).
- Continuity stays out of the predicate (ruling R13, part 2): Tran's Definition 1.9 assumes $u \in C(\Omega)$ and $F$ continuous, and in Lean continuity of $u$ and of $F$, and openness of $\Omega$, are hypotheses of the theorems that need them.
- **Extension beyond Tran, disclosed.** Tran defines the differentials and viscosity solutions on open sets only. For $\Omega$ not open, the predicate also tests at the points of $\Omega$ on its boundary, with supergradients relative to $\Omega$, which is a one-sided condition there. This is our extension, not Tran's definition. Because the differential is relative to $\Omega$, the predicate never looks at $u$ outside $\Omega$.
- $u$ and $F$ are total functions on $\mathbb{R}^n$ and $\mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n$. Only their values on $\Omega$ (in the first two arguments of $F$) enter.
- The book presents this definition as equivalent to the earlier test-function definition, and says so as a consequence of Theorem 1.8 without a separate statement; here the differential form is the definition, and the equivalence, for open $\Omega$ and continuous $u$, is a theorem ([[Static-Viscosity-Test-Function-Equivalence]]).

Vacuity check: the definition is satisfiable (the example above, or any $C^1$ classical subsolution on an open set by [[Static-Classical-Solution-Is-Viscosity-Solution]]) and not always true (a function with $F(x, u(x), p) > 0$ at some supergradient fails). It contains no derivative, integral, infimum, supremum or division of its own: the derivatives are the supergradients, which are an $\varepsilon$-predicate, so no junk value arises. The only vacuous effect is intended: points with $D^+_\Omega u(x) = \emptyset$ impose no condition, and an isolated point of $\Omega$ has every $p$ as a relative supergradient, so there the predicate asks $F(x, u(x), p) \le 0$ for all $p$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsStaticViscositySubsolution`, in `PDEBase.Spec.HamiltonJacobi.StaticViscosity`

```lean
PDEBase.HamiltonJacobi.IsStaticViscositySubsolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
