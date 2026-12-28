---
type: "theorem"
title: "Characterization of the projected Aubry set by loops"
summary: "For a periodic Tonelli Lagrangian L, c = H̄(0) and every δ > 0, y is in the projected Aubry set if and only if the actions of L + c along loops at y of duration more than δ have greatest lower bound 0."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations", "weak-kam", "aubry-set"]
aliases: ["Theorem 7.42 of Tran", "Remark 7.43 of Tran"]
lean: ["PDEBase.Control.mem_projectedAubrySet_iff_loops"]
challenge: "Challenges.PDEBase.Control.AubryLagrangian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-42-AUBRY-LOOPS"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then for every $\delta > 0$ the [[Projected-Aubry-Set-By-Loops]] of $L$ at level $c$ and duration $\delta$ equals the [[Projected-Aubry-Set]] of $H$ at level $c$: a point $y$ is in the projected Aubry set if and only if
$$
\inf\Bigl\{\int_0^t \bigl(L(\gamma, \gamma') + c\bigr)\, ds : t > \delta,\ \gamma \in \mathrm{AC}([0, t], \mathbb{T}^n),\ \gamma(0) = \gamma(t) = y\Bigr\} = 0 .
$$

## Why it matters

It identifies the Aubry set, defined through the PDE as the set of vertices $y$ at which $S(\cdot, y)$ is a solution, with the geometric set of points through which long loops cost almost nothing. It shows that Definition 7.44 is a definition of the same set, whatever $\delta > 0$ is fixed, and it is the source of the minimizing loops from which Proposition 7.46 and Remark 7.47 build calibrated curves ([[Periodic-Metric-Subsolution-Differentiable-On-Aubry]], [[Aubry-Calibrated-Line]]).

## Proof idea

The actions of loops are $\ge 0$, since $0 = v(y) - v(y) \le \int (L + c)$ for any periodic subsolution $v$. If the infimum is $0$ but $y \notin \mathcal{A}$, the proof of [[Projected-Aubry-Set-Nonempty]] gives a subsolution $\psi_y$ that is strict, $H(x, D\psi_y) < c - \varepsilon_y$, on a ball $B(y, r_y)$; a minimizing loop of small action is $C^2$ with speed bounded independently of its duration (Theorem D.6 and the speed bound of Appendix D), so it spends a time $r_y / C$ in the ball, and integrating $L + H(x, D\psi_y) \ge \gamma' \cdot D\psi_y$ along it gives action $\ge \varepsilon_y r_y / C$, a contradiction. Conversely, if the infimum at some $\delta$ is positive, the infimum at a smaller $\sigma = \delta / k$ is positive too (going $k$ times around a loop, Remark 7.43), $L(y, 0) + c > 0$, so $H(y, q) < c$ for some $q$; splitting curves from $y$ to nearby $x$ into short ones, which stay near $y$, and long ones, closed into loops by a short segment, gives $S(x, y) \ge \min\{q \cdot (x - y), a/2\}$ near $y$ ([[Periodic-Metric-Subsolution-Action-Formula]]). Then $q$ is a subdifferential of $S(\cdot, y)$ at $y$ with $H(y, q) < c$, so the supersolution test fails at $y$ and $y \notin \mathcal{A}$.

## Fidelity

1. Tran (2021), Theorem 7.42, label `thm: equivalent characterization of Aubry set`, `chapter-weakkam.tex`, lines 1800–1808; proof lines 1811–1936; Remark 7.43, lines 1938–1948; Definition 7.44, lines 1952–1959.
2. Differences from the book:
   - The book's "for any fixed $\delta > 0$" is read, with Remark 7.43, as: for every $\delta > 0$, membership in $\mathcal{A}$ is equivalent to the loop condition at $\delta$. Remark 7.43, which only comments, has no separate statement: the independence of $\delta$ is part of this one.
   - The book's infimum equal to $0$ is "$0$ is the greatest lower bound" ([[Projected-Aubry-Set-By-Loops]]; owner's decision 4 of 13 December 2026), and the level $\overline{H}(0)$ is a [[Cell-Constant]] $c$ (owner's decision 2).
   - Loops on $\mathbb{T}^n$ are lifts ending at $y$ and starting at $y + k$, $k \in \mathbb{Z}^n$, with integrable velocity and action ([[Loop-Action-Values]]). The book assumes `eq: H weak KAM` of $H$; the library assumes the Tonelli conditions of $L$.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ and $c = 0$, every point is in both sets (constant loops have action $0$, and $S \equiv 0$ is a solution). For $L = \frac12\lvert v\rvert^2 + V(x)$ with $V \ge 0$ periodic and vanishing exactly on $\mathbb{Z}^n$, $\overline{H}(0) = 0$ and both sets are $\mathbb{Z}^n$, so the statement separates points.
4. Misprints: row 74 of `paper_registry/misprints/Tran2021.md`: the statement prints durations $t > \delta$, the proof and Remark 7.43 use $T \ge \delta$; the infimum is the same, and the formal statement uses $t > \delta$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.AubryLagrangian`

**Lean:** `PDEBase.Control.mem_projectedAubrySet_iff_loops`, in `PDEBase.Control.AubryLagrangian`

```lean
PDEBase.Control.mem_projectedAubrySet_iff_loops {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c) {δ : ℝ}
  (hδ : 0 < δ) :
  PDEBase.HamiltonJacobi.projectedAubrySetByLoops L c δ =
    PDEBase.HamiltonJacobi.projectedAubrySet (PDEBase.Control.hamOfTonelli L) c
```

**Proof record:** [[Projected-Aubry-Set-Loop-Characterization.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Aubry-Set]]
- [[Projected-Aubry-Set-By-Loops]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
