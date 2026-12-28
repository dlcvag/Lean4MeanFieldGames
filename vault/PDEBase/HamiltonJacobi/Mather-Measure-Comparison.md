---
type: "theorem"
title: "Two cell solutions compared on Mather measures are ordered"
summary: "For a periodic Tonelli Lagrangian with H̄(0) = 0, if two continuous periodic solutions u, ū of the cell problem satisfy ∫ ū dν ≤ ∫ u dν for every Mather measure ν, then ū ≤ u."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "comparison"]
aliases: ["Theorem 7.30 of Tran"]
lean: ["PDEBase.HamiltonJacobi.le_of_integral_le_matherMeasures"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-30-MATHER-COMPARISON"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]), and let $u$ and $\bar u$ be continuous, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) and [[Cell-Solution]]s of $H(x, Du) = 0$. Suppose that for every [[Mather-Measure]] $\nu$ of $L$, a probability measure on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]),
$$
\int \bar u(x_q)\, d\nu(q, v) \le \int u(x_q)\, d\nu(q, v),
$$
where $x_q$ is the representative of $q$ in the unit cell. Then $\bar u(x) \le u(x)$ for every $x \in \mathbb{R}^n$.

## Why it matters

It is a comparison principle for the degenerate cell problem, where solutions are not unique: the Mather measures decide. It is a variant of the uniqueness set theorem ([[Projected-Mather-Set-Uniqueness]], Theorem 7.14) proved by the nonlinear adjoint method instead of by calibrated curves, and taken from Mitake and Tran.

## Proof idea

Fix $x_0$. Let $w^\varepsilon$, $\bar w^\varepsilon$ solve the regularized Cauchy problem from the mollified $u$, $\bar u$ ([[Regularized-Cauchy-Existence]]), and $\sigma^\varepsilon$ the backward adjoint kernel of $w^\varepsilon$ from $x_0$ ([[Backward-Adjoint-Kernel-Existence]]). Convexity of $H$ makes $\bar w^\varepsilon - w^\varepsilon$ a subsolution of the linearized equation, so $\int (\bar w^\varepsilon - w^\varepsilon)\sigma^\varepsilon\,dx$ is nonincreasing in $t$, and $(\bar w^\varepsilon - w^\varepsilon)(x_0, 1) \le \int_0^1\!\int (\bar w^\varepsilon - w^\varepsilon)\sigma^\varepsilon$. Along a subsequence the measures of [[Backward-Adjoint-Mather-Measure]] converge to a Mather measure $\nu$, and $w^\varepsilon \to u$, $\bar w^\varepsilon \to \bar u$ uniformly ([[Regularized-Cauchy-Closeness]]), so $\bar u(x_0) - u(x_0) \le \int (\bar u - u)\,d\nu \le 0$.

## Fidelity

1. Tran (2021), Theorem 7.30, label `thm: CP with Mather measures`, `chapter-weakkam.tex`, lines 1422–1431; proof lines 1437–1459, after Mitake and Tran. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, the sketch of 7.30.
2. Differences from the book:
   - The normalization $\overline{H}(0) = 0$ is the hypothesis that $u$ and $\bar u$ solve the cell problem at level $0$, which forces $\overline{H}(0) = 0$ (the owner's decision 2).
   - The book's $u, \bar u \in \mathrm{Lip}(\mathbb{T}^n)$ are continuous periodic functions here; a continuous periodic solution of the cell problem is Lipschitz, so nothing is lost.
   - The book integrates $u$ and $\bar u$ against $\nu$ on $\mathbb{T}^n \times \mathbb{R}^n$; here they are evaluated at the cell representative of the position, which, for periodic functions, is the same function on the torus. Both integrands are bounded and measurable, so the integrals are true integrals, not Lean's value $0$.
   - The hypotheses are made on $L$, not on $H$.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The book's proof needs it: it builds the solutions $w^\varepsilon$ and $\bar w^\varepsilon$ of `eq:C1` ([[Regularized-Cauchy-Existence]]), lets them converge to $u$ and $\bar u$ by Lemma 7.26 ([[Regularized-Cauchy-Closeness]]), and takes a Mather measure as the limit of Theorem 7.29 ([[Backward-Adjoint-Mather-Measure]]), along a subsequence that exists because of the support bound of Lemma 7.25; the statement takes none of these objects as hypotheses. $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. Vacuity check: the hypotheses hold with $\bar u = u$ for any continuous periodic cell solution at level $0$ (for $L(x, v) = \frac12\lvert v\rvert^2$, $u = 0$). The hypothesis on Mather measures is not empty: Mather measures exist, by Theorem 7.9 ([[Mather-Minimization-Flow-Invariant]]), whose minimum is attained. If none existed the statement would claim $\bar u \le u$ for every pair of solutions, which is false (solutions differ by constants), so the statement is not true for an empty reason. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather`

**Lean:** `PDEBase.HamiltonJacobi.le_of_integral_le_matherMeasures`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjointMather`

```lean
PDEBase.HamiltonJacobi.le_of_integral_le_matherMeasures {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L))
  {u ū : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
  (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hu : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 0 u)
  (hū_cont : Continuous ū) (hū_per : AnalysisBase.Domains.IsPeriodic ū)
  (hū : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 0 ū)
  (hle :
    ∀ (ν : MeasureTheory.ProbabilityMeasure (PDEBase.Control.TorusPhase n)),
      PDEBase.Control.IsMatherMeasure L ν →
        ∫ (q : PDEBase.Control.TorusPhase n), ū (AnalysisBase.Domains.torusSection n q.1) ∂↑ν ≤
          ∫ (q : PDEBase.Control.TorusPhase n), u (AnalysisBase.Domains.torusSection n q.1) ∂↑ν)
  (x : EuclideanSpace ℝ (Fin n)) : ū x ≤ u x
```

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Cell-Solution]]
- [[Mather-Measure]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Phase-Space]]
<!-- generated:end -->
