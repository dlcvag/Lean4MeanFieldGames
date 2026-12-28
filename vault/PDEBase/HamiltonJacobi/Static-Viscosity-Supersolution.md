---
type: "definition"
title: "Viscosity supersolution of a static first-order equation (differential form)"
summary: "The viscosity supersolution test inequality on Ω with differentials relative to Ω: F(x,u(x),p) ≥ 0 for every x in Ω and every Fréchet subgradient p of u at x relative to Ω."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsStaticViscositySupersolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^n$, let $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, and let $u : \mathbb{R}^n \to \mathbb{R}$. The predicate is the viscosity supersolution test inequality on $\Omega$ with differentials relative to $\Omega$: $u$ satisfies it for $F(x, u(x), Du(x)) = 0$ in $\Omega$ if
$$
F(x, u(x), p) \ge 0 \qquad \text{for every } x \in \Omega \text{ and every } p \in D^-_\Omega u(x),
$$
where $p \in D^-_\Omega u(x)$ means that for every $\varepsilon > 0$, $u(x) + p \cdot (y - x) - \varepsilon \lvert y - x \rvert \le u(y)$ for all $y \in \Omega$ close enough to $x$. For $\Omega$ open, $D^-_\Omega u(x)$ is the [[Frechet-Subdifferential]] $D^-u(x)$, and for continuous $u$ this is Tran's viscosity supersolution. The other half is [[Static-Viscosity-Subsolution]], and both together give [[Static-Viscosity-Solution]]. This is the static counterpart of [[Viscosity-Supersolution]].

## Why it matters

It extends the notion of a supersolution to non-differentiable functions by testing at the generalized gradients from below, so that, with the subsolution half, one obtains a notion of solution for which comparison and uniqueness hold. [[Frechet-Differentials-Touching]] shows it is equivalent to testing against $C^1$ functions touching $u$ from below.

## Behaviour

The predicate does not require $u$ or $F$ continuous or $\Omega$ open, depends only on the values of $u$ on $\Omega$, and points where $D^-_\Omega u(x) = \emptyset$ impose nothing. At a point $x$ in the interior of $\Omega$ where $u$ is differentiable, $D^-_\Omega u(x) = \{\nabla u(x)\}$ and the test reduces to $F(x, u(x), \nabla u(x)) \ge 0$. At a point of $\Omega$ on its boundary this fails: the relative subdifferential can be larger than $\{\nabla u(x)\}$ (for $u(y) = y$ on $\Omega = [0, \infty)$ it is $(-\infty, 1]$ at $0$), so the test asks more. Example: for $n = 1$, $F(x, r, p) = 1 - p^2$ and $u(y) = \lvert y \rvert$: at $x \ne 0$ the only $p$ is $\pm 1$ and $F = 0$, and at $0$ the subdifferential is $[-1, 1]$ where $1 - p^2 \ge 0$, so $u$ is a supersolution on $\mathbb{R}$. Reversing the sign of $F$ (the equation $p^2 - 1 = 0$) destroys this for $\lvert y \rvert$ at $0$, since $p = 0$ gives $-1 < 0$.

## Fidelity

Tran (2021), Definition 1.9, `chapter1-HJ.tex`, lines 481–484 (inequality (supersolution_viscosity)), with the subdifferential of Definition 1.7 (lines 392–399). The relative subdifferential is `PDEBase.HamiltonJacobi.frechetSubdiffWithin`, in the same `Spec/` file. Differences are as for [[Static-Viscosity-Subsolution]]:

- Tran's notion is the case of continuous $u$ on open $\Omega$, where the relative and ambient subdifferentials agree: `isStaticViscositySupersolution_iff_of_isOpen` restates the predicate with the ambient `AnalysisBase.Convex.frechetSubdiff` (owner's ruling R13 of 4 December 2026, `pending_decisions.md`, `docs/SPEC_CHANGES.md`).
- Continuity stays out of the predicate (ruling R13, part 2): continuity of $u$ and of $F$, and openness of $\Omega$, are hypotheses of the theorems that need them.
- **Extension beyond Tran, disclosed.** For $\Omega$ not open, the predicate also tests at the points of $\Omega$ on its boundary, with subgradients relative to $\Omega$, a one-sided condition that Tran, who works on open sets only, does not consider. The predicate never looks at $u$ outside $\Omega$.
- $u$ and $F$ are total functions on $\mathbb{R}^n$ and $\mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n$.
- The inequality $F \ge 0$ and the use of $D^-$ match the book.

Vacuity check: the definition is satisfiable (the example above, or any $C^1$ classical supersolution on an open set by [[Static-Classical-Solution-Is-Viscosity-Solution]]) and not always true. The statement contains no derivative, integral, infimum, supremum or division of its own, so no junk value arises. The only vacuous effect is intended: points with $D^-_\Omega u(x) = \emptyset$ impose no condition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsStaticViscositySupersolution`, in `PDEBase.Spec.HamiltonJacobi.StaticViscosity`

```lean
PDEBase.HamiltonJacobi.IsStaticViscositySupersolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
