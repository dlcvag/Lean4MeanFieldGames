---
type: "definition"
title: "Viscosity supersolution of a Hamilton–Jacobi equation"
summary: "A function u on ℝ × ℝ^d such that whenever u - φ has a local minimum relative to I × ℝ^d at (t₀, x₀) ∈ I × ℝ^d for φ ∈ C¹(ℝ × ℝ^d), ∂_t φ(t₀, x₀) + H(t₀, x₀, D_x φ(t₀, x₀)) ≥ 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsViscositySupersolution"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be a set of times, and let $H : \mathbb{R} \to \mathbb{R}^d \to (\mathbb{R}^d)^* \to \mathbb{R}$ be a Hamiltonian. A function $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is a **viscosity supersolution** of $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$ if, for every continuously differentiable function $\varphi \in C^1(\mathbb{R} \times \mathbb{R}^d)$, every $t_0 \in I$, and every $x_0 \in \mathbb{R}^d$ such that $u - \varphi$ has a local minimum at $(t_0, x_0)$ relative to $I \times \mathbb{R}^d$ (that is, $u(t_0, x_0) - \varphi(t_0, x_0) \le u - \varphi$ at the points of $I \times \mathbb{R}^d$ near $(t_0, x_0)$),
$$
D\varphi(t_0, x_0)(1, 0) + H\bigl(t_0, x_0, D_x \varphi(t_0, x_0)\bigr) \ge 0,
$$
where $D\varphi(t_0, x_0)(1, 0)$ is the time partial derivative of $\varphi$ at $(t_0, x_0)$ and $D_x \varphi(t_0, x_0) = D\varphi(t_0, x_0) \circ \mathrm{inr}$ is the spatial Fréchet derivative of $\varphi$ at $(t_0, x_0)$.

## Why it matters

Viscosity supersolutions provide the lower half of the Crandall–Lions notion of [[Viscosity-Solution]], testing PDE inequalities on nondifferentiable functions via smooth touching functions from below.

## Fidelity

This formalizes Evans (2010), §10.1.1, condition (17), printed pp. 582–583, and §10.2, printed p. 586. As in [[Viscosity-Subsolution]], Lean allows a general time set $I \subseteq \mathbb{R}$ and a time-dependent Hamiltonian $H(t, x, p)$ with $p \in (\mathbb{R}^d)^*$, tests against globally $C^1$ functions (proved equivalent, for open $I$, to $C^\infty(I \times \mathbb{R}^d)$ test functions in [[Viscosity-Smooth-Test-Equivalence]]), and keeps continuity and initial data separate from the interior PDE predicate. Further:

- The local minimum of $u - \varphi$ is taken relative to $I \times \mathbb{R}^d$ (`IsLocalMinOn … (I ×ˢ univ)`), so the predicate depends only on the values of $u$ on $I \times \mathbb{R}^d$, not on how $u$ is extended outside it (owner's ruling, 3 December 2026; `docs/SPEC_CHANGES.md`). When $I$ is open, as in Evans, relative and ambient local minima coincide (`isViscositySupersolution_iff_isLocalMin`), and the predicate is exactly Evans's.
- **Extension beyond Evans, disclosed.** For a time set $I$ that is not open, such as a closed interval, the predicate also tests at the points of $I \times \mathbb{R}^d$ on the boundary of $I$ in time, against minima relative to $I \times \mathbb{R}^d$. This is our extension, not Evans's definition, which is stated on open sets only.

Vacuity check: the predicate is satisfiable (e.g., $H \equiv 0$, $u \equiv 0$). Because `ContDiff ℝ 1 φ` holds on $\mathbb{R} \times \mathbb{R}^d$, `fderiv ℝ φ (t₀, x₀)` is always a genuine classical Fréchet derivative. No integrals or divisions appear.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsViscositySupersolution`, in `PDEBase.Spec.HamiltonJacobi.Viscosity`

```lean
PDEBase.HamiltonJacobi.IsViscositySupersolution {d : ℕ} (I : Set ℝ)
  (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
  (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
