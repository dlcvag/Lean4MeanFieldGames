---
type: "definition"
title: "Viscosity solution of a Hamilton–Jacobi equation"
summary: "A function on ℝ × ℝ^d that is both a viscosity subsolution and a viscosity supersolution of ∂_t u + H(t, x, D_x u) = 0 on I × ℝ^d."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsViscositySolution"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be a set of times, and let $H : \mathbb{R} \to \mathbb{R}^d \to (\mathbb{R}^d)^* \to \mathbb{R}$ be a Hamiltonian. A function $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is a **viscosity solution** of $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$ if it is both a [[Viscosity-Subsolution|viscosity subsolution]] and a [[Viscosity-Supersolution|viscosity supersolution]] of $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$. Both halves test with extrema of $u - \varphi$ relative to $I \times \mathbb{R}^d$, so the predicate depends only on the values of $u$ on $I \times \mathbb{R}^d$.

## Why it matters

This is the standard weak solution concept for first-order Hamilton–Jacobi equations, consistent with classical solutions ([[Classical-Solution-Is-Viscosity-Solution]], [[Viscosity-Solution-Consistency]]) and stable under uniform limits and dynamic programming.

## Fidelity

This formalizes Evans (2010), §10.1.1, Definition, printed pp. 582–583, and §10.2, printed p. 586, for the interior PDE conditions. Unlike Evans's Definition on p. 582, which bundles boundedness, uniform continuity on $\mathbb{R}^n \times [0, T]$, and the initial condition $u = g$ at $t = 0$, Lean keeps `IsViscositySolution` purely as the conjunction of `IsViscositySubsolution` and `IsViscositySupersolution` on $I \times \mathbb{R}^d$, stating regularity and initial data explicitly in theorems.

Both halves test with extrema of $u - \varphi$ relative to $I \times \mathbb{R}^d$ (`IsLocalMaxOn`, `IsLocalMinOn` on `I ×ˢ univ`), by the owner's ruling of 3 December 2026 (`docs/SPEC_CHANGES.md`), so changing $u$ outside $I \times \mathbb{R}^d$ never changes whether it is a viscosity solution. For open $I$, as in Evans ($(0, \infty)$ in §10.1, $(0, T)$ in §10.2), relative and ambient extrema coincide and this is exactly Evans's definition. **Extension beyond Evans, disclosed:** for a time set $I$ that is not open, such as a closed interval, the predicate also imposes the one-sided tests at the points of $I \times \mathbb{R}^d$ on the boundary of $I$ in time; this is our extension, since Evans defines viscosity solutions on open sets only.

Vacuity check: satisfiable (e.g., $H \equiv 0$, $u \equiv 0$) and directly delegates to [[Viscosity-Subsolution]] and [[Viscosity-Supersolution]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsViscositySolution`, in `PDEBase.Spec.HamiltonJacobi.Viscosity`

```lean
PDEBase.HamiltonJacobi.IsViscositySolution {d : ℕ} (I : Set ℝ)
  (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
  (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
