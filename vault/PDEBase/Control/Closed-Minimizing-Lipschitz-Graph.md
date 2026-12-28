---
type: "theorem"
title: "Minimizing closed measures live on a Lipschitz graph"
summary: "For a periodic Tonelli Lagrangian, a continuous periodic solution u of the cell problem at c = H̄(0) and a closed probability measure ν with ∫ L dν = −c: u is differentiable at x with Du(x) = D_vL(x, v) for (x, v) over the support of ν, and the support is a Lipschitz graph (Theorem 7.21)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.21 of Tran", "thm: weak invariance Lip graph"]
lean: ["PDEBase.Control.closed_minimizing_lipschitzGraph"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-21-CLOSED-LIP-GRAPH"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), let $c \in \mathbb{R}$ and let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) and a [[Cell-Solution]] of $H(x, Du) = c$ at $0$. Let $\nu$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) that is a [[Closed-Measure]], with the [[Torus-Lagrangian]] $\nu$-integrable and
$$
\int L \, d\nu = -c .
$$
Then:

1. for every $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$ whose projection $([x], v)$ lies in the support of $\nu$, $u$ is differentiable at $x$ and $Du(x) = D_v L(x, v)$ ([[Lagrangian-Gradients]]);
2. there is $C \in \mathbb{R}$ such that $\lvert v - w\rvert \le C \lvert x - y\rvert$ for all such $(x, v)$ and $(y, w)$.

## Why it matters

A minimizer of Mañé's linear problem ([[Mather-Minimization-Closed-Measures]]) is supported on the graph of $x \mapsto D_p H(x, Du(x))$, which is Lipschitz: the measure is determined by its projection. This is the step from which [[Closed-Minimizing-Is-Mather]] follows.

## Proof idea

Show that $u$ calibrates the orbits through the support of $\nu$, as in [[Mather-Set-Calibrated]]; then [[Calibrated-Curve-Differentiability]] gives (i), and the arguments of [[Projected-Mather-Set-Second-Difference]] and [[Lipschitz-Graph-Theorem]] give $\lvert Du(x) - Du(y)\rvert \le C\lvert x - y\rvert$ on the projected support, hence (ii) since $v = D_p H(x, Du(x))$ with $D_p H$ Lipschitz on bounded sets. Owner's decision 5 of 13 December 2026: the statement is the book's, and its proof may leave the book's route, which goes through Lemma 7.20, formalized here in a weaker form (finding `TRAN-LEM-7-20-CONSTANT`). A route that avoids it: integrate $v \cdot Du^\varepsilon - L - c \le C\varepsilon$ for a mollified solution $u^\varepsilon$ against $\nu$, so that $\int (L + c - v \cdot Du^\varepsilon) \, d\nu \to 0$, and conclude calibration on the support.

## Fidelity

1. Tran (2021), Theorem 7.21, label `thm: weak invariance Lip graph`, `chapter-weakkam.tex`, lines 792–797; proof lines 799–812.
2. Differences from the book:
   - Owner's decision 5 of 13 December 2026: the statement is the book's, and its proof may leave the book's route, which goes through Lemma 7.20, formalized here in a weaker form (finding `TRAN-LEM-7-20-CONSTANT`). A route that avoids it: integrate $v \cdot Du^\varepsilon - L - c \le C\varepsilon$ for a mollified solution $u^\varepsilon$ against $\nu$, so that $\int (L + c - v \cdot Du^\varepsilon) \, d\nu \to 0$, and conclude calibration on the support.
   - "Supported on a Lipschitz graph in $\mathbb{T}^n \times \mathbb{R}^n$" is (ii): velocities over the support are a Lipschitz function of position. In the lift $\lvert x - y\rvert$ is at least the distance on the torus, so (ii) in the lift follows from the torus statement; for $x - y \in \mathbb{Z}^n$ it says $v = w$.
   - The book's hypothesis $\overline{H}(0) = -\int L \, d\nu$ is $\int L \, d\nu = -c$ with $L$ integrable; the solution $u$ fixes $c = \overline{H}(0)$. The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: the hypotheses hold for every Mather measure with integrable speed, for example $\delta_{([0], 0)}$ for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$, $u = 0$. They are not empty conditions: for the same $L$, Lebesgue measure on $\mathbb{T}^1$ times $\frac12(\delta_{1} + \delta_{-1})$ is closed but has $\int L \, d\nu = \frac12 \ne -c$, so it is excluded, as it must be, since its support is not a graph.
4. Misprints: row 70 of `paper_registry/misprints/Tran2021.md` (the theorem cites `eq: cell 0`, defined only at line 907); row 78 (unbalanced parenthesis, line 802); row 79 (line 818 prints $\lvert Dv(x) - Dv(y)\rvert$ where $\lvert v(x) - v(y)\rvert$ is meant). The formal statement uses the meant readings.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.closed_minimizing_lipschitzGraph`, in `Challenges.PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.closed_minimizing_lipschitzGraph {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_cont : Continuous u) (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hu : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c u)
  {ν : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n)}
  (hν : PDEBase.Control.IsClosedMeasure ↑ν)
  (hνL : MeasureTheory.Integrable (PDEBase.Control.torusLagrangian L) ↑ν)
  (hmin : ∫ (q : PDEBase.Control.TorusPhase n), PDEBase.Control.torusLagrangian L q ∂↑ν = -c) :
  (∀ z ∈ PDEBase.Control.torusPhaseProj n ⁻¹' (↑ν).support,
      DifferentiableAt ℝ u z.1 ∧ gradient u z.1 = PDEBase.Control.DvL L z.1 z.2) ∧
    ∃ C,
      ∀ z ∈ PDEBase.Control.torusPhaseProj n ⁻¹' (↑ν).support,
        ∀ w ∈ PDEBase.Control.torusPhaseProj n ⁻¹' (↑ν).support, ‖z.2 - w.2‖ ≤ C * ‖z.1 - w.1‖
```

## Lean dependencies

- [[Cell-Solution]]
- [[Closed-Measure]]
- [[Lagrangian-Gradients]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Lagrangian]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
