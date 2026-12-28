---
type: "theorem"
title: "Existence of a positive backward adjoint kernel"
summary: "For a periodic Tonelli Lagrangian, ε > 0, a C² periodic datum g, the solution w of the regularized Cauchy problem from g, and x₀, the backward adjoint equation eq:sig with terminal value δ_{x₀} has a weak solution, positive on ℝ^n × (0, 1)."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam", "adjoint-method", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_backwardAdjointKernel"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-BACKWARD-KERNEL-EXISTENCE"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]), let $\varepsilon > 0$, let $g : \mathbb{R}^n \to \mathbb{R}$ be $C^2$ and $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]), let $w$ be a [[Regularized-Cauchy-Solution]] of $\varepsilon w_t + H(x, Dw) = \varepsilon^4\Delta w$ with $w(\cdot, 0) = g$, and let $x_0 \in \mathbb{R}^n$. Then there is a function $\sigma$ that is a [[Backward-Adjoint-Kernel]] for $H$, $\varepsilon$, $w$ and $x_0$, with $\sigma(x, t) > 0$ for all $x \in \mathbb{R}^n$ and $t \in (0, 1)$.

## Why it matters

Lemma 7.28 ([[Backward-Adjoint-Kernel-Mass]]) and Theorems 7.29 and 7.30 take such a kernel as given; without existence they would be vacuous. In the book the datum is $u^{\varepsilon^4}$ ([[Mollifier-Regularization]]), which is smooth and periodic.

## Proof idea

The drift $b(x, t) = D_pH(x, Dw(x, t))$ is bounded, and smooth for $t > 0$. Reversing time, $s = 1 - t$, the equation becomes a forward Fokker–Planck equation $\varepsilon\sigma_s = \varepsilon^4\Delta\sigma + \operatorname{div}(b\sigma)$ on $\mathbb{T}^n$, whose fundamental solution with pole at $x_0$ exists, is continuous for $s > 0$ up to $s = 1$, and is positive by the strong maximum principle (Aronson's estimates for bounded drifts). The weak identity is integration by parts against the test function, with the Dirac terminal value recovered as $s \to 0$.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, lines 1339–1350: after `eq:sig` the book says that it is clear that $\sigma^\varepsilon > 0$ in $\mathbb{T}^n \times (0, 1)$, and that $\sigma^\varepsilon$ is basically the fundamental solution of the backward equation. It is asserted with no proof and no number, so this note carries the tag `project-lemma`.
2. Differences from the book:
   - Uniqueness is not stated: the book says "basically the fundamental solution" and uses no uniqueness, and uniqueness in the weak class of [[Backward-Adjoint-Kernel]] needs a duality argument for a drift that is only bounded near $t = 0$.
   - The datum $g$ is any $C^2$ periodic function, which covers the book's $u^{\varepsilon^4}$.
   - The hypotheses are made on $L$, not on $H$.
3. Vacuity check: for $L(x, v) = \lvert v\rvert^2/2$, $g = 0$, $w = 0$, the periodized backward heat kernel described in [[Backward-Adjoint-Kernel]] is a positive kernel; $w$ exists for every datum ([[Regularized-Cauchy-Existence]]).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.exists_backwardAdjointKernel`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.exists_backwardAdjointKernel {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {ε : ℝ} (hε : 0 < ε)
  {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
  (hg_per : AnalysisBase.Domains.IsPeriodic g) {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  (hw : PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) ε g w)
  (x₀ : EuclideanSpace ℝ (Fin n)) :
  ∃ σ,
    PDEBase.HamiltonJacobi.IsBackwardAdjointKernel (PDEBase.Control.hamOfTonelli L) ε w x₀ σ ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ∈ Set.Ioo 0 1, 0 < σ (x, t)
```

## Lean dependencies

- [[Backward-Adjoint-Kernel]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Regularized-Cauchy-Solution]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
