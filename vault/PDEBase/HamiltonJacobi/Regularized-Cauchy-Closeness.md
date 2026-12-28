---
type: "theorem"
title: "Solutions of the regularized Cauchy problems stay within $C \\varepsilon$ of the cell solution"
summary: "For a periodic Tonelli Lagrangian with H̄(0) = 0, a continuous periodic cell solution u and a standard mollifier, there is C with |w^ε - u| + |φ^ε - u| ≤ Cε on the torus times [0, 1] for the solutions of eq:C1 and eq:C2, for every ε ∈ (0, 1)."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam"]
aliases: ["Lemma 7.26 of Tran"]
lean: ["PDEBase.HamiltonJacobi.regularizedCauchy_sub_le"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-7-26-CLOSENESS"
authored_by: ["claude"]
---

## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]] with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]), let $u$ be continuous, $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]) and a [[Cell-Solution]] of $H(x, Du) = 0$, and let $\rho$ be a [[Standard-Mollifier]]. There is a constant $C$ such that for every $\varepsilon \in (0, 1)$, every [[Regularized-Cauchy-Solution]] $w$ of $\varepsilon w_t + H(x, Dw) = \varepsilon^4\Delta w$ with $w(\cdot, 0) = u^{\varepsilon^4}$ (the [[Mollifier-Regularization]] of $u$ by $\rho$ at scale $\varepsilon^4$), and every regularized Cauchy solution $\phi$ of the same equation with $\phi(\cdot, 0) = u$,
$$
\lvert w(x, t) - u(x)\rvert + \lvert \phi(x, t) - u(x)\rvert \le C\varepsilon \qquad \text{for all } x \in \mathbb{R}^n,\ t \in [0, 1].
$$

## Why it matters

When $\overline{H}(0) = 0$, the first-order problem started at $u$ stays at $u$; the lemma says the regularized problems, which have smooth solutions and adjoint kernels, stay close to it, which is what lets Theorem 7.30 compare two cell solutions through the regularized ones.

## Proof idea

Doubling of variables, as in the rate of convergence for the static problem: maximize $w(x, t) - u(y) - \lvert x - y\rvert^2/(2\varepsilon^2) - K\varepsilon t$; the Lipschitz bounds give $\lvert x - y\rvert \le C\varepsilon^2$ at the maximum, and the sub- and supersolution tests with $K$ large rule out a positive maximum at $t > 0$; at $t = 0$, $\lvert u^{\varepsilon^4} - u\rvert \le C\varepsilon^4$. The lower bound is symmetric, and $\lvert w - \phi\rvert \le C\varepsilon^4$ by comparison.

## Fidelity

1. Tran (2021), Lemma 7.26, label `lem:ep`, `chapter-weakkam.tex`, lines 1261–1268; proof lines 1272–1326 (the lower bound is omitted there).
2. Differences from the book:
   - The normalization $\overline{H}(0) = 0$ is the hypothesis that $u$ is a continuous periodic solution of the cell problem at level $0$, which forces $\overline{H}(0) = 0$ (the owner's decision 2).
   - "$C$" is read as independent of $\varepsilon \in (0, 1)$, chosen before $w$ and $\phi$; the book's statement does not quantify $\varepsilon$, and the section works with $\varepsilon$ small. The norms are suprema over $\mathbb{R}^n \times [0, 1]$.
   - The hypotheses are made on $L$, not on $H$.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The book's proof needs it: the doubling of variables uses that $w^\varepsilon$ is Lipschitz in space with a constant independent of $\varepsilon$, which is Lemma 7.25 ([[Regularized-Cauchy-Gradient-Bound]]). $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. The proof uses the Lipschitz bound of Lemma 7.25 ([[Regularized-Cauchy-Gradient-Bound]]), whose Bernstein step uses the coercivity added above.
4. Vacuity check: both solutions exist ([[Regularized-Cauchy-Existence]]); for $L(x, v) = \lvert v\rvert^2/2$ and $u = 0$, $w = \phi = 0$. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.regularizedCauchy_sub_le`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.regularizedCauchy_sub_le {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L))
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
  (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hu : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 0 u)
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : PDEBase.HamiltonJacobi.IsStandardMollifier ρ) :
  ∃ C,
    ∀ ε ∈ Set.Ioo 0 1,
      ∀ (w φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) ε
            (PDEBase.HamiltonJacobi.mollify ρ (ε ^ 4) u) w →
          PDEBase.HamiltonJacobi.IsRegularizedCauchySolution (PDEBase.Control.hamOfTonelli L) ε u
              φ →
            ∀ (x : EuclideanSpace ℝ (Fin n)),
              ∀ t ∈ Set.Icc 0 1, |w (x, t) - u x| + |φ (x, t) - u x| ≤ C * ε
```

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Cell-Solution]]
- [[Mollifier-Regularization]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Regularized-Cauchy-Solution]]
- [[Smooth-Periodic-Function]]
- [[Standard-Mollifier]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
