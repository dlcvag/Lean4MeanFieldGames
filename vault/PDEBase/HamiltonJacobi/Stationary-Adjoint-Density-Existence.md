---
type: "theorem"
title: "Existence and uniqueness of the stationary adjoint density"
summary: "For a periodic Tonelli Lagrangian, ε > 0 and a classical solution u of the viscous cell problem, the adjoint equation -div(D_pH(x, Du) σ) - εΔσ = 0 has exactly one continuous periodic nonnegative weak solution of mass 1."
tags: ["pde", "hamilton-jacobi", "weak-kam", "adjoint-method", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.existsUnique_stationaryAdjointDensity"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-ADJOINT-DENSITY-EXISTENCE"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]), let $\varepsilon > 0$ and $c \in \mathbb{R}$, and let $u$ be a [[Viscous-Cell-Solution]] of $H(x, Du) = \varepsilon\Delta u + c$. Then there is exactly one function $\sigma : \mathbb{R}^n \to \mathbb{R}$ that is a [[Stationary-Adjoint-Density]] for $H$, $\varepsilon$ and $u$.

## Why it matters

Without it the statements that take a stationary adjoint density as a hypothesis, Lemma 7.24 ([[Viscous-Cell-Hessian-Adjoint-Bound]]) and Theorem 7.23, would be vacuous, and uniqueness makes the book's measures $\mu^\varepsilon$ well defined.

## Proof idea

The operator $\mathcal{L}^\varepsilon\varphi = D_pH(x, Du)\cdot D\varphi - \varepsilon\Delta\varphi$ on $C^2(\mathbb{T}^n)$ has a one-dimensional kernel (the constants, by the strong maximum principle), and is Fredholm of index $0$ between Hölder spaces; so its adjoint has a one-dimensional kernel, spanned by a function that is positive by the Krein–Rutman theorem, or by the Harnack inequality for the adjoint equation. Normalizing its mass gives $\sigma$. Equivalently, $\sigma\,dx$ is the unique invariant probability of the nondegenerate diffusion $dX = -D_pH(X, Du(X))\,dt + \sqrt{2\varepsilon}\,dB$ on $\mathbb{T}^n$, whose density is continuous by elliptic regularity.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, lines 1044–1048: the book says that $0$ is the principal eigenvalue of $(\mathcal{L}^\varepsilon)^*$, so that `eq: adjoint 0 ep` has a unique nonnegative solution $\sigma^\varepsilon$ with mass $1$. It is asserted in prose, with no number and no proof, so this note carries the tag `project-lemma`: it is the statement the book asserts, made precise, and is needed so that the statements using $\sigma^\varepsilon$ are not vacuous.
2. Differences from the book: uniqueness and existence are in the class of the [[Stationary-Adjoint-Density]] definition (continuous, periodic, nonnegative, mass $1$, weak form against $C^2$ periodic tests); the book's $\sigma^\varepsilon$ is smooth. Hypotheses are those of the chapter, made on $L$.
3. Vacuity check: the hypotheses hold for $L(x, v) = \lvert v\rvert^2/2$, $u = 0$ and $c = 0$; the unique density there is $\sigma = 1$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.existsUnique_stationaryAdjointDensity`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.existsUnique_stationaryAdjointDensity {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {ε c : ℝ} (hε : 0 < ε)
  {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu : PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L) ε c u) :
  ∃! σ, PDEBase.HamiltonJacobi.IsStationaryAdjointDensity (PDEBase.Control.hamOfTonelli L) ε u σ
```

## Lean dependencies

- [[Periodic-Tonelli-Lagrangian]]
- [[Stationary-Adjoint-Density]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Viscous-Cell-Solution]]
<!-- generated:end -->
