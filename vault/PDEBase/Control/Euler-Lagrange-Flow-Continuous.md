---
type: "theorem"
title: "Continuity of the Euler–Lagrange flow"
summary: "For a periodic Tonelli Lagrangian the map (t, x, v) ↦ Φ_t(x, v) is jointly continuous."
tags: ["pde", "calculus-of-variations", "weak-kam", "lagrangian", "dynamical-systems"]
aliases: []
lean: ["PDEBase.Control.continuous_eulerLagrangeFlow"]
challenge: "Challenges.PDEBase.Control.EulerLagrangeFlow"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-CH7-EL-FLOW-CONTINUOUS"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $\Phi$ be the [[Euler-Lagrange-Flow]] of $L$. The map $(t, x, v) \mapsto \Phi_t(x, v)$ from $\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^n$ to $\mathbb{R}^n \times \mathbb{R}^n$ is continuous.

## Why it matters

Continuity makes the time-$t$ maps measurable, so that flow invariance can be tested on bounded continuous functions ([[Flow-Invariant-Measure-Integral-Characterization]]); it passes calibration from the supports of Mather measures to their closure ([[Mather-Set-Calibrated]]); and it is used in every limit of the chapter.

## Proof idea

In the Hamiltonian form (see [[Euler-Lagrange-Curve-Existence-Uniqueness]]) the vector field is $C^1$, so the solutions depend continuously on the initial data and the time (Grönwall), locally uniformly on compact time intervals; the change of variables $(x, v) \mapsto (x, D_v L(x, v))$ and its inverse are continuous.

## Fidelity

1. Project lemma with no number: Tran (2021), `chapter-weakkam.tex`, lines 320–324. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.1.
2. Differences from the book: The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. Continuity is joint in time and initial data, which is what the limits in the book use.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ (a [[Periodic-Tonelli-Lagrangian]] with $\theta = 1$) the flow is $\Phi_t(x, v) = (x + tv, v)$, for which the statement can be checked by hand; it is not the identity.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`

**Lean:** `PDEBase.Control.continuous_eulerLagrangeFlow`, in `PDEBase.Control.EulerLagrangeFlow`

```lean
PDEBase.Control.continuous_eulerLagrangeFlow {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) :
  Continuous fun p => PDEBase.Control.eulerLagrangeFlow L p.1 p.2
```

**Proof record:** [[Euler-Lagrange-Flow-Continuous.proof]]

## Lean dependencies

- [[Euler-Lagrange-Flow]]
- [[Periodic-Tonelli-Lagrangian]]
<!-- generated:end -->
