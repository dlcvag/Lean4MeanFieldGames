---
type: "theorem"
title: "S(·, y) is differentiable at y on the projected Aubry set"
summary: "For a periodic Tonelli Lagrangian L, c = H̄(0) and y in the projected Aubry set, x ↦ S(x, y) is differentiable at x = y."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Proposition 7.46 of Tran"]
lean: ["PDEBase.Control.differentiableAt_periodicMetricSubsolution"]
challenge: "Challenges.PDEBase.Control.AubryLagrangian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-PROP-7-46-METRIC-DIFF"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. If $y$ is in the [[Projected-Aubry-Set]] of $H$ at level $c$, then the function $x \mapsto S(x, y)$, with $S$ the [[Periodic-Metric-Subsolution]] of $H$ at level $c$, is differentiable at $x = y$.

## Why it matters

At a vertex $y$ outside the Aubry set, $S(\cdot, y)$ has a corner (it fails the supersolution test there); on the Aubry set the corner disappears. With [[Aubry-Calibrated-Line]] it says that every subsolution has the same gradient at a point of the Aubry set, so the Aubry set carries a well-defined momentum, the first step toward the graph property of the Aubry set in weak KAM theory.

## Proof idea

By [[Projected-Aubry-Set-Loop-Characterization]] there are loops $\gamma_k$ at $y$ of durations $t_k \to \infty$ and actions of $L + c$ tending to $0$; minimizing, they are $C^2$ orbits of the Euler–Lagrange flow with speed bounded uniformly, and a subsequence converges in $C^1$ locally to $\gamma : [0, \infty) \to \mathbb{T}^n$, $\gamma(0) = y$. Comparing with [[Periodic-Metric-Subsolution-Action-Formula]] and using $S(y, y) = 0 \le S(y, \gamma(t)) + S(\gamma(t), y)$ forces $S(\gamma(t), y) = \int_0^t (L + c)$ along $\gamma$; the same on $(-\infty, 0]$ gives a curve on $\mathbb{R}$ calibrated by $S(\cdot, y)$. Then [[Calibrated-Curve-Differentiability]] at $t = 0$, an interior time, gives differentiability at $y$.

## Fidelity

1. Tran (2021), Proposition 7.46, label `prop: differentiability in Aubry`, `chapter-weakkam.tex`, lines 2009–2012; proof lines 2015–2066.
2. Differences from the book:
   - The book's level $\overline{H}(0)$ is a [[Cell-Constant]] $c$ at $0$ (owner's decision 2 of 13 December 2026). Points of $\mathbb{T}^n$ are given by their lifts in $\mathbb{R}^n$, and $S(\cdot, y)$ is a periodic function on $\mathbb{R}^n$.
   - The book assumes `eq: H weak KAM` of $H$; the library assumes the Tonelli conditions of $L$.
   - The proof applies Theorem 7.6 to $S(\cdot, y)$ along a curve calibrated on all of $\mathbb{R}$; $S(\cdot, y)$ is a solution there because $y \in \mathcal{A}$, so the printed theorem applies, and [[Calibrated-Curve-Differentiability]] applies as well.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ and $c = 0$, $S \equiv 0$ and every point is in the Aubry set, so the hypotheses hold and the conclusion is true. For $L = \frac12\lvert v\rvert^2 + V(x)$ with $V \ge 0$ periodic and vanishing exactly on $\mathbb{Z}^n$, $\overline{H}(0) = 0$, the Aubry set is $\mathbb{Z}^n$, and $S(\cdot, 0)$ is not smooth everywhere (in dimension one, for even $V$ with $V > 0$ off $\mathbb{Z}$, $S(x, 0) = \min\{\int_0^x \sqrt{2V}, \int_x^1 \sqrt{2V}\}$ on $[0, 1]$ has a corner at $x = 1/2$), so differentiability at the vertex $0$ is a real claim.
4. Misprints: row 75 of `paper_registry/misprints/Tran2021.md`, in the proof (line 2034): the action in the first inequality lacks $\overline{H}(0)$; the next display has it. It does not affect the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.AubryLagrangian`

**Lean:** `PDEBase.Control.differentiableAt_periodicMetricSubsolution`, in `PDEBase.Control.AubryLagrangian`

```lean
PDEBase.Control.differentiableAt_periodicMetricSubsolution {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c)
  {y : EuclideanSpace ℝ (Fin n)}
  (hy : y ∈ PDEBase.HamiltonJacobi.projectedAubrySet (PDEBase.Control.hamOfTonelli L) c) :
  DifferentiableAt ℝ
    (fun x =>
      PDEBase.HamiltonJacobi.periodicMetricSubsolution (PDEBase.Control.hamOfTonelli L) c x y)
    y
```

**Proof record:** [[Periodic-Metric-Subsolution-Differentiable-On-Aubry.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Metric-Subsolution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Aubry-Set]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
