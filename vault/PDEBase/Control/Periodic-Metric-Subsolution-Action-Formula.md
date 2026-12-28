---
type: "theorem"
title: "Action formula for S(x, y) on the torus"
summary: "For a periodic Tonelli Lagrangian L and c = H̄(0), S(x, y) is the greatest lower bound of the actions ∫₀ᵗ (L(γ, γ') + c) ds of absolutely continuous curves on the torus from y to x, over all t > 0."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations", "weak-kam", "aubry-set"]
aliases: ["Theorem 7.41 of Tran", "critical Mañé potential"]
lean: ["PDEBase.Control.isGLB_freeTimeAction"]
challenge: "Challenges.PDEBase.Control.AubryLagrangian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-41-METRIC-ACTION"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then for all $x, y \in \mathbb{R}^n$, the value $S(x, y)$ of the [[Periodic-Metric-Subsolution]] of $H$ at level $c$ is the greatest lower bound of the [[Free-Time-Action-Values]] of $L$ at level $c$ from $y$ to $x$:
$$
S(x, y) = \inf\Bigl\{\int_0^t \bigl(L(\gamma(s), \gamma'(s)) + c\bigr)\, ds : t > 0,\ \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n),\ \gamma(0) = y,\ \gamma(t) = x\Bigr\}.
$$

## Why it matters

It turns the PDE definition of $S$, a supremum over subsolutions, into a variational one, a minimal cost of travel from $y$ to $x$; in weak KAM theory $S$ is the critical Mañé potential. Everything in the Lagrangian description of the Aubry set rests on it: the characterization by loops ([[Projected-Aubry-Set-Loop-Characterization]]), the differentiability of $S(\cdot, y)$ on the Aubry set ([[Periodic-Metric-Subsolution-Differentiable-On-Aubry]]) and the calibrated curves of [[Aubry-Calibrated-Line]].

## Proof idea

The book derives it from the representation of the maximal subsolution on $\mathbb{R}^n$ (Theorem 2.47): $m_c(x, y)$ is the infimum of the actions of $L + c$ over curves in $\mathbb{R}^n$ from $y$ to $x$ in free time. On the torus only periodic subsolutions count, and $S(x, y) = \inf_{k \in \mathbb{Z}^n} m_c(x, y + k)$; an infimum over the lifts $y + k$ of the starting point is an infimum over curves on $\mathbb{T}^n$. Directly: every periodic Lipschitz subsolution $v$ satisfies $v(x) - v(y) \le \int_0^t (L + c)$ along any such curve (Lemma 6.14), so $S(x, y)$ is a lower bound; and the function $x \mapsto \inf$ of the actions is itself a Lipschitz periodic subsolution vanishing at $y$, so the bound is the greatest one. Only convexity and superlinearity of $L$ in $v$ and its continuity are needed.

## Fidelity

1. Tran (2021), Theorem 7.41, label `thm: representation of S(x,y)`, `chapter-weakkam.tex`, lines 1787–1794 (display `eq: rep of S(x,y)`); the book gives no proof beyond citing Theorem 2.47 (`chapter2-HJ.tex`, lines 1719–1727).
2. Differences from the book:
   - The statement is self-contained on the torus: it does not pass through the $\mathbb{R}^n$ formula of Theorem 2.47, which is stated elsewhere, and the torus is read through integer translations, as in the other Tran statements.
   - The book's infimum is written as "greatest lower bound of the set", so that no junk value of an infimum can make it true (owner's decision 4 of 13 December 2026).
   - The book's level $\overline{H}(0)$ is a [[Cell-Constant]] $c$ at $0$ (owner's decision 2). Curves on $\mathbb{T}^n$ are lifts, absolutely continuous curves are paths of integrable velocities with integrable action ([[Free-Time-Action-Values]], finding `TRAN-DEF-2-22-AC`).
   - The book assumes `eq: H weak KAM` of $H$ and calls $L$ "the Lagrangian corresponding to this $H$"; the library assumes the Tonelli conditions of $L$ and takes $H$ to be its Hamiltonian.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$, $c = 0$ (witnessed by the solution $0$), both sides are $\min_{k \in \mathbb{Z}^n} 0 = 0$, since the cost of going from $y + k$ to $x$ in time $t$ is $\lvert x - y - k\rvert^2 / (2t) \to 0$ as $t \to \infty$. The set of actions is nonempty (straight segments), so the greatest lower bound is not vacuous.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.AubryLagrangian`

**Lean:** `PDEBase.Control.isGLB_freeTimeAction`, in `PDEBase.Control.AubryLagrangian`

```lean
PDEBase.Control.isGLB_freeTimeAction {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c)
  (x y : EuclideanSpace ℝ (Fin n)) :
  IsGLB (PDEBase.HamiltonJacobi.freeTimeActionValues L c x y)
    (PDEBase.HamiltonJacobi.periodicMetricSubsolution (PDEBase.Control.hamOfTonelli L) c x y)
```

**Proof record:** [[Periodic-Metric-Subsolution-Action-Formula.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Free-Time-Action-Values]]
- [[Periodic-Metric-Subsolution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
