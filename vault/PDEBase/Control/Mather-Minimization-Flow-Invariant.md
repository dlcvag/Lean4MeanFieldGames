---
type: "theorem"
title: "Mather's minimization problem over flow-invariant measures"
summary: "For a periodic Tonelli Lagrangian L and c = H̄(0), −c is the least value of ∫ L dμ over flow-invariant probability measures μ on 𝕋ⁿ × ℝⁿ with L integrable (Theorem 7.9)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Theorem 7.9 of Tran", "Mather's minimization problem"]
lean: ["PDEBase.Control.isLeast_integral_flowInvariant"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-9-MATHER-MIN"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then $-c$ is the least element of the set of numbers $\int L \, d\mu$, where $\mu$ ranges over the probability measures on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) that are a [[Flow-Invariant-Measure]] for $L$ and for which the [[Torus-Lagrangian]] is $\mu$-integrable. That is,
$$
\overline{H}(0) = -\min\Bigl\{\int L \, d\mu : \mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n) \text{ flow invariant}\Bigr\},
$$
and the minimum is attained.

## Why it matters

It is Mather's characterization of the critical value: $-\overline{H}(0)$ is the least average action of an invariant measure. Its minimizers are the [[Mather-Measure]]s, so it also says that Mather measures exist, which makes the [[Mather-Set]] and every statement about it non-vacuous.

## Proof idea

Lower bound: for a solution $u$ of the cell problem, the subsolution inequality along the orbit through $(x, v)$ gives $u(x(1)) - u(x) \le \int_0^1 (L + c)$; integrating over an invariant $\mu$ the left side vanishes. Attainment: take a backward characteristic $\xi$ of $u$ (the weak KAM theorem and its backward characteristics), whose speed is bounded, and the time averages $\mu_t$ of $\delta_{(\xi(s), \xi'(s))}$ over $[t, 0]$. They are supported in $\mathbb{T}^n \times \overline{B}(0, C)$, so a subsequence converges narrowly to a probability measure $\mu$; calibration gives $\int L \, d\mu_t + c = (u(x) - u(\xi(t)))/\lvert t\rvert \to 0$, and the group law of the flow ([[Euler-Lagrange-Flow-Group-Law]]) shows that $\mu$ is invariant.

## Fidelity

1. Tran (2021), Theorem 7.9, label `thm: another char of H bar at 0`, `chapter-weakkam.tex`, lines 337–343; proof lines 355–397.
2. Differences from the book:
   - The book writes an infimum; its proof constructs a measure that attains it. Stated with `IsLeast`, which is stronger and avoids the value of $\inf$ of an empty set or a set unbounded below (owner's decision 4 of 13 December 2026).
   - Measures for which $L$ is not integrable are left out; $L$ is bounded below, so they have $\int L = +\infty$ and do not affect the infimum.
   - The book's level $\overline{H}(0)$ is a number $c$ given by a [[Cell-Constant]] or by a continuous periodic [[Cell-Solution]] at $c$, which forces $c = \overline{H}(0)$ (owner's decision 2 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ and the minimum $0$ is attained at $\delta_{([0], 0)}$. The flow is a genuine flow ([[Euler-Lagrange-Curve-Existence-Uniqueness]]): if it were the identity, every probability measure would be invariant and the least value would be $\min_{x, v} L(x, v) = -\max_x H(x, 0)$, which differs from $-\overline{H}(0)$ in general: for $L(x, v) = \frac12\lvert v\rvert^2 - Df(x) \cdot v$ with $f$ smooth, periodic and not constant, $H(x, p) = \frac12\lvert p + Df(x)\rvert^2$, so $\overline{H}(0) = 0$ (with solution $u = -f$) while $\max_x H(x, 0) > 0$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.isLeast_integral_flowInvariant`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.isLeast_integral_flowInvariant {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c) :
  IsLeast
    {r |
      ∃ μ,
        PDEBase.Control.IsFlowInvariant L ↑μ ∧
          MeasureTheory.Integrable (PDEBase.Control.torusLagrangian L) ↑μ ∧
            r = ∫ (q : PDEBase.Control.TorusPhase n), PDEBase.Control.torusLagrangian L q ∂↑μ}
    (-c)
```

**Proof record:** [[Mather-Minimization-Flow-Invariant.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Flow-Invariant-Measure]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Lagrangian]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
