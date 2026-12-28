---
type: "theorem"
title: "Mañé's relaxed problem over closed measures"
summary: "For a periodic Tonelli Lagrangian L and c = H̄(0), −c is the least value of ∫ L dν over closed probability measures ν on 𝕋ⁿ × ℝⁿ with L integrable (Theorem 7.18)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.18 of Tran", "thm: relaxed problem for H bar at 0", "Mañé's relaxed problem"]
lean: ["PDEBase.Control.isLeast_integral_closedMeasure"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-18-RELAXED"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then $-c$ is the least element of the set of numbers $\int L \, d\nu$, where $\nu$ ranges over the probability measures on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) that are a [[Closed-Measure]] and for which the [[Torus-Lagrangian]] is $\nu$-integrable:
$$
\overline{H}(0) = -\min_{\nu \in \mathcal{F}} \int L \, d\nu .
$$

## Why it matters

The constraint of closed measures is linear and independent of $L$, so this is a linear programming characterization of $\overline{H}(0)$, with the same value as Mather's nonlinear problem ([[Mather-Minimization-Flow-Invariant]]). Its minimizers are Mather measures ([[Closed-Minimizing-Is-Mather]]).

## Proof idea

Lower bound: mollify a solution $u$ of the cell problem; $u^\varepsilon$ is smooth, periodic and satisfies $H(x, Du^\varepsilon) \le c + C\varepsilon$, so by the Legendre transform $v \cdot Du^\varepsilon(x) - L(x, v) \le c + C\varepsilon$. Integrating against a closed $\nu$ kills the first term, so $\int L \, d\nu \ge -c - C\varepsilon$. Attainment: the Mather measure of Theorem 7.9 has compact support, so its speed is integrable, and it is closed by [[Flow-Invariant-Measure-Closed]].

## Fidelity

1. Tran (2021), Theorem 7.18, label `thm: relaxed problem for H bar at 0`, `chapter-weakkam.tex`, lines 692–698; proof lines 704–757.
2. Differences from the book:
   - Stated with `IsLeast` (owner's decision 4 of 13 December 2026); measures with $L$ not integrable are left out, as in [[Mather-Minimization-Flow-Invariant]].
   - [[Closed-Measure]] includes the integrability of $\lvert v\rvert$, which every measure of finite action has (owner's decision 3).
   - The book's level $\overline{H}(0)$ is a number $c$ given by a [[Cell-Constant]] or by a continuous periodic [[Cell-Solution]] at $c$, which forces $c = \overline{H}(0)$ (owner's decision 2 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ and the minimum $0$ is attained at the closed measure $\delta_{([0], 0)}$. Closedness is a real constraint: without it the least value would be $\min L = -\max_x H(x, 0)$, which differs from $-\overline{H}(0)$ for the example $L = \frac12\lvert v\rvert^2 - Df(x) \cdot v$ of [[Mather-Minimization-Flow-Invariant]].
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.isLeast_integral_closedMeasure`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.isLeast_integral_closedMeasure {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c) :
  IsLeast
    {r |
      ∃ ν,
        PDEBase.Control.IsClosedMeasure ↑ν ∧
          MeasureTheory.Integrable (PDEBase.Control.torusLagrangian L) ↑ν ∧
            r = ∫ (q : PDEBase.Control.TorusPhase n), PDEBase.Control.torusLagrangian L q ∂↑ν}
    (-c)
```

**Proof record:** [[Mather-Minimization-Closed-Measures.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Closed-Measure]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Lagrangian]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
