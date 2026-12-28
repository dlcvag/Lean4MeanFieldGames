---
type: "definition"
title: "Viscosity subsolution of a Hamilton–Jacobi equation"
summary: "A function u on ℝ × ℝ^d such that whenever u - φ has a local maximum relative to I × ℝ^d at (t₀, x₀) ∈ I × ℝ^d for φ ∈ C¹(ℝ × ℝ^d), ∂_t φ(t₀, x₀) + H(t₀, x₀, D_x φ(t₀, x₀)) ≤ 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsViscositySubsolution"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be a set of times, and let $H : \mathbb{R} \to \mathbb{R}^d \to (\mathbb{R}^d)^* \to \mathbb{R}$ be a Hamiltonian. A function $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is a **viscosity subsolution** of $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$ if, for every continuously differentiable function $\varphi \in C^1(\mathbb{R} \times \mathbb{R}^d)$, every $t_0 \in I$, and every $x_0 \in \mathbb{R}^d$ such that $u - \varphi$ has a local maximum at $(t_0, x_0)$ relative to $I \times \mathbb{R}^d$ (that is, $u - \varphi \le u(t_0, x_0) - \varphi(t_0, x_0)$ at the points of $I \times \mathbb{R}^d$ near $(t_0, x_0)$),
$$
D\varphi(t_0, x_0)(1, 0) + H\bigl(t_0, x_0, D_x \varphi(t_0, x_0)\bigr) \le 0,
$$
where $D\varphi(t_0, x_0)(1, 0)$ is the time partial derivative of $\varphi$ at $(t_0, x_0)$ and $D_x \varphi(t_0, x_0) = D\varphi(t_0, x_0) \circ \mathrm{inr}$ is the spatial Fréchet derivative of $\varphi$ at $(t_0, x_0)$.

## Why it matters

Hamilton–Jacobi equations rarely admit global classical solutions because characteristics cross and gradients develop kinks. Viscosity subsolutions provide the upper half of the Crandall–Lions notion of [[Viscosity-Solution]], allowing PDE inequalities to be tested on nondifferentiable functions via smooth touching functions from above.

## Fidelity

This formalizes Evans (2010), §10.1.1, condition (16), printed pp. 582–583, and §10.2, printed p. 586. Differences from Evans:
- Evans considers autonomous Hamiltonians $u_t + H(Du, x) = 0$ on $(0, \infty) \times \mathbb{R}^n$ (or $(0, T) \times \mathbb{R}^n$), whereas Lean allows a general time set $I \subseteq \mathbb{R}$ and a time-dependent Hamiltonian $H(t, x, p)$ with $p \in (\mathbb{R}^d)^*$.
- Evans tests against $C^\infty$ functions on the open cylinder and bundles continuity/boundedness and initial conditions into the definition of a viscosity solution; Lean tests against globally `ContDiff ℝ 1` functions and separates continuity and initial data into theorem hypotheses. Equivalence with $C^\infty(I \times \mathbb{R}^d)$ test functions, for open $I$, is proved in [[Viscosity-Smooth-Test-Equivalence]].
- The local maximum of $u - \varphi$ is taken relative to $I \times \mathbb{R}^d$ (`IsLocalMaxOn … (I ×ˢ univ)`), so the predicate depends only on the values of $u$ on $I \times \mathbb{R}^d$, not on how $u$ is extended outside it (owner's ruling, 3 December 2026; `docs/SPEC_CHANGES.md`). When $I$ is open, as in Evans ($(0, \infty)$ or $(0, T)$), $I \times \mathbb{R}^d$ is a neighbourhood of each of its points, relative and ambient local maxima coincide (`isViscositySubsolution_iff_isLocalMax`), and the predicate is exactly Evans's.
- **Extension beyond Evans, disclosed.** Evans defines viscosity solutions on open sets only. For a time set $I$ that is not open, such as a closed interval $[0, T]$, the predicate also tests at the points $(t_0, x_0)$ with $t_0 \in I$ on the boundary of $I$, against maxima relative to $I \times \mathbb{R}^d$. This is our extension, a one-sided condition at the end points of $I$, and not Evans's definition. At such points a relative maximum doesn't force $D(u - \varphi) = 0$, so for instance a classical solution need not be a viscosity solution there; [[Classical-Solution-Is-Viscosity-Solution]] assumes $I$ open.

Vacuity check: the predicate is satisfiable (e.g., $H \equiv 0$, $u \equiv 0$). Because `ContDiff ℝ 1 φ` holds on $\mathbb{R} \times \mathbb{R}^d$, `fderiv ℝ φ (t₀, x₀)` is always a genuine classical Fréchet derivative. No integrals or divisions appear.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsViscositySubsolution`, in `PDEBase.Spec.HamiltonJacobi.Viscosity`

```lean
PDEBase.HamiltonJacobi.IsViscositySubsolution {d : ℕ} (I : Set ℝ)
  (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
  (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
