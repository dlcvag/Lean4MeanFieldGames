---
type: "theorem"
title: "Solutions of the cell problem are calibrated on the Mather set"
summary: "For a periodic Tonelli Lagrangian, a continuous periodic solution u of the cell problem at c = H̄(0) and (x, v) in the Mather set, u(π Φ_{t'}(x, v)) − u(π Φ_t(x, v)) = ∫ₜ^{t'} (L(Φ_s(x, v)) + c) ds for t ≤ t' (Lemma 7.12)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Lemma 7.12 of Tran", "lem: invariant of points in Mather set"]
lean: ["PDEBase.Control.isCalibrated_matherSet"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-12-MATHER-CALIBRATED"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), let $c \in \mathbb{R}$ and let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) and a [[Cell-Solution]] of $H(x, Du) = c$ at $0$, so that $c = \overline{H}(0)$. Let $\Phi$ be the [[Euler-Lagrange-Flow]] of $L$ and let $(x, v)$ be in the lift of the [[Mather-Set]] of $L$. Then for all $t \le t'$, writing $\Phi_s(x, v) = (x(s), v(s))$,
$$
u(x(t')) - u(x(t)) = \int_t^{t'} \bigl(L(x(s), v(s)) + c\bigr) \, ds .
$$

## Why it matters

Orbits in the Mather set are calibrated by every solution of the cell problem, so the theory of calibrated curves applies to them: solutions are differentiable on the projected Mather set with $Du(x) = D_v L(x, v)$ ([[Calibrated-Curve-Differentiability]]), which gives the energy level ([[Mather-Set-Energy-Level]]) and the Lipschitz graph theorem ([[Lipschitz-Graph-Theorem]]).

## Proof idea

The subsolution inequality along curves gives $\le$ for every $(x, v)$. For a Mather measure $\mu$, integrate the difference of the two sides over $\mu$: invariance makes the left side integrate to $0$, and minimality ($\int L \, d\mu = -c$, [[Mather-Minimization-Flow-Invariant]]) makes the right side integrate to $0$. A nonnegative continuous function with integral $0$ vanishes on the support of $\mu$. Both sides are continuous in $(x, v)$ ([[Euler-Lagrange-Flow-Continuous]]), so equality passes to the closure of the union of the supports.

## Fidelity

1. Tran (2021), Lemma 7.12, label `lem: invariant of points in Mather set`, `chapter-weakkam.tex`, lines 427–435; proof lines 440–452.
2. Differences from the book:
   - The book proves the identity on the support of each Mather measure and states it on the closure $\widetilde{\mathcal{M}}_0$; passing to the closure needs the continuity of both sides in $(x, v)$, a step the book leaves out. The statement is the book's.
   - $\pi \Phi_t(x, v)$ is the first component of the flow in the lift; $u$ is periodic, so the lift does not matter. The integrand is continuous in $s$, so the integral is a genuine one.
   - The book's level $\overline{H}(0)$ is a number $c$ given by a [[Cell-Constant]] or by a continuous periodic [[Cell-Solution]] at $c$, which forces $c = \overline{H}(0)$ (owner's decision 2 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. The book's $u \in \mathrm{Lip}(\mathbb{T}^n)$ is a continuous periodic solution; Lipschitz continuity follows.
3. Vacuity check: Mather measures exist for every [[Periodic-Tonelli-Lagrangian]] ([[Mather-Minimization-Flow-Invariant]]), so the Mather set and its projection are nonempty and the statement is not vacuous through an empty set; for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ and the solutions are the constants, and the Mather set is $\mathbb{T}^n \times \{0\}$. There $\Phi_s(x, 0) = (x, 0)$ and both sides are $0$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.isCalibrated_matherSet`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.isCalibrated_matherSet {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_cont : Continuous u) (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hu : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u)
  {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ PDEBase.Control.matherSet L)
  {t t' : ℝ} (htt' : t ≤ t') :
  u (PDEBase.Control.eulerLagrangeFlow L t' z).1 - u (PDEBase.Control.eulerLagrangeFlow L t z).1 =
    ∫ (s : ℝ) in t..t',
      L (PDEBase.Control.eulerLagrangeFlow L s z).1 (PDEBase.Control.eulerLagrangeFlow L s z).2 + c
```

**Proof record:** [[Mather-Set-Calibrated.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Euler-Lagrange-Flow]]
- [[Mather-Set]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
