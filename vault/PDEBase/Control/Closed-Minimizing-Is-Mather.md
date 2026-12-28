---
type: "theorem"
title: "Minimizing closed measures are Mather measures"
summary: "For a periodic Tonelli Lagrangian L and c = H̄(0), a closed probability measure ν on 𝕋ⁿ × ℝⁿ with L integrable and ∫ L dν = −c is a Mather measure (Theorem 7.19)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.19 of Tran", "thm: weak invariance implies strong one"]
lean: ["PDEBase.Control.isMatherMeasure_of_closed_minimizing"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-19-CLOSED-MATHER"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Let $\nu$ be a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) that is a [[Closed-Measure]], with the [[Torus-Lagrangian]] $\nu$-integrable and
$$
\int L \, d\nu = -c .
$$
Then $\nu$ is a [[Mather-Measure]] of $L$.

## Why it matters

Minimizers of Mañé's linear problem are invariant: the linear relaxation loses nothing, so Mather measures can be found by linear programming, as in the nonlinear adjoint method later in the chapter, which produces closed minimizing measures.

## Proof idea

By [[Closed-Minimizing-Lipschitz-Graph]] $\nu$ is supported on a Lipschitz graph $\{(x, D_p H(x, Du(x)))\}$ on which the orbits are calibrated, so the flow restricted to the support is the flow of the Lipschitz vector field $x \mapsto D_p H(x, Du(x))$ on the projected support. A closed measure supported on the graph of a Lipschitz vector field is invariant under its flow (the closedness says that the projected measure solves the stationary continuity equation for that field, whose solutions are invariant). Then $\nu$ is invariant with $\int L \, d\nu = -c$, the minimum ([[Mather-Minimization-Flow-Invariant]]). Owner's decision 5 of 13 December 2026: the statement is the book's, and its proof may leave the book's route, which goes through Lemma 7.20, formalized here in a weaker form (finding `TRAN-LEM-7-20-CONSTANT`). A route that avoids it: integrate $v \cdot Du^\varepsilon - L - c \le C\varepsilon$ for a mollified solution $u^\varepsilon$ against $\nu$, so that $\int (L + c - v \cdot Du^\varepsilon) \, d\nu \to 0$, and conclude calibration on the support.

## Fidelity

1. Tran (2021), Theorem 7.19, label `thm: weak invariance implies strong one`, `chapter-weakkam.tex`, lines 760–767; outline of proof lines 769–812, through Lemma 7.20 and Theorem 7.21. Results of Mañé, Bernard, and Fathi and Siconolfi.
2. Differences from the book:
   - Owner's decision 5 of 13 December 2026: the statement is the book's, and its proof may leave the book's route, which goes through Lemma 7.20, formalized here in a weaker form (finding `TRAN-LEM-7-20-CONSTANT`). A route that avoids it: integrate $v \cdot Du^\varepsilon - L - c \le C\varepsilon$ for a mollified solution $u^\varepsilon$ against $\nu$, so that $\int (L + c - v \cdot Du^\varepsilon) \, d\nu \to 0$, and conclude calibration on the support.
   - The book's hypothesis $\overline{H}(0) = -\int L \, d\nu$ is $\int L \, d\nu = -c$ with $L$ integrable. The book's level $\overline{H}(0)$ is a number $c$ given by a [[Cell-Constant]] or by a continuous periodic [[Cell-Solution]] at $c$, which forces $c = \overline{H}(0)$ (owner's decision 2 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: Mather measures with integrable speed satisfy the hypotheses ([[Mather-Minimization-Flow-Invariant]], [[Flow-Invariant-Measure-Closed]]). The conclusion is not implied by the hypotheses through a definition: for $L(x, v) = \frac12\lvert v\rvert^2$, $\nu = $ Lebesgue measure on $\mathbb{T}^1$ times $\frac12(\delta_1 + \delta_{-1})$ is closed and invariant but not minimizing ($\int L = \frac12 > 0 = -c$), and the hypothesis $\int L = -c$ is what excludes it.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.isMatherMeasure_of_closed_minimizing`, in `Challenges.PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.isMatherMeasure_of_closed_minimizing {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c)
  {ν : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n)}
  (hν : PDEBase.Control.IsClosedMeasure ↑ν)
  (hνL : MeasureTheory.Integrable (PDEBase.Control.torusLagrangian L) ↑ν)
  (hmin : ∫ (q : PDEBase.Control.TorusPhase n), PDEBase.Control.torusLagrangian L q ∂↑ν = -c) :
  PDEBase.Control.IsMatherMeasure L ν
```

## Lean dependencies

- [[Cell-Constant]]
- [[Closed-Measure]]
- [[Mather-Measure]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Lagrangian]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
