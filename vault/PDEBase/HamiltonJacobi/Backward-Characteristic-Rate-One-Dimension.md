---
type: "theorem"
title: "In one dimension backward characteristics have average velocity within 1/|t| of Hbar'(p)"
summary: "In dimension one, Hbar is differentiable at p, and every backward characteristic xi of a cell solution at p satisfies |(xi(t) - xi(0))/t - Hbar'(p)| <= 1/|t| for all t < 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.backwardCharacteristic_rate_one_dim"]
challenge: "Challenges.PDEBase.HamiltonJacobi.OptimalRate"
task: "TRAN-LEM-6-23"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $n = 1$, let $H$ be a [[Periodic-Coercive-Hamiltonian]] that is a [[Tonelli-Hamiltonian]], with [[Effective-Hamiltonian]] $\overline{H}$, and let $p \in \mathbb{R}$. Then

1. $\overline{H}$ is differentiable at $p$;
2. for every continuous [[Smooth-Periodic-Function|$1$-periodic]] [[Cell-Solution|solution]] $v$ of the cell problem at $p$ and every [[Backward-Characteristic]] $\xi$ of $v$ at level $\overline{H}(p)$,
$$\Big\lvert \frac{\xi(t) - \xi(0)}{t} - \overline{H}'(p) \Big\rvert \le \frac{1}{\lvert t \rvert} \qquad \text{for all } t < 0.$$

## Why it matters

It verifies the hypothesis of [[Optimal-Rate-From-Characteristics]] in one dimension, uniformly in $p$, and so gives [[Optimal-Rate-One-Dimension]].

## Proof idea

If $\overline{H}(p) = \min \overline{H}$, then $\overline{H}'(p) = 0$ and $\xi$ cannot cross a whole period: otherwise periodicity would give $\xi(t)/t \to 1/T \ne 0$; so $\xi$ stays in an interval of length $1$. Otherwise $\xi' = D_pH(\xi, p + v'(\xi))$ has a fixed sign, the change of variables $x = \xi(s)$ gives $\lvert t \rvert = \int_{\xi(t)}^{0} dx / F_1(x)$ with $F_1$ periodic and positive, and Lemma 6.24 ([[Periodic-Integral-Mean-Bound]]) bounds the error by $1/\lvert t \rvert$, with $\overline{H}'(p) = (\int_0^1 dx/F_1)^{-1}$.

## Fidelity

1. Tran (2021), Lemma 6.23 (`lem: optimal upper bound 1d`), `chapter-convextorus.tex`, statement lines 1228–1237, proof lines 1239–1306.
2. Differences from the book: the book uses $\overline{H}'(p)$ without assuming that it exists; the text before it states $\overline{H} \in C^1(\mathbb{R})$ in one dimension (line 1225, and Exercise `exercise H bar C^1`, lines 1377–1381). Item 1 makes that differentiability part of the statement, so that $\overline{H}'(p)$, Mathlib's gradient, is not a junk value. The book's solution in $\mathbb{T}$ is a continuous periodic solution on $\mathbb{R}$, and the book's $\xi : (-\infty, 0] \to \mathbb{R}$ is a backward characteristic in the sense of Theorem 6.11.
3. Vacuity check: the hypotheses can be met ($H = \frac12 q^2$, $v = 0$, $\xi(t) = x + tp$, where the bound holds with $0$ on the left). Division by $t$ is only for $t < 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.OptimalRate`

**Lean:** `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_one_dim`, in `PDEBase.HamiltonJacobi.OptimalRate`

```lean
PDEBase.HamiltonJacobi.backwardCharacteristic_rate_one_dim {θ : ℝ}
  {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hT : PDEBase.HamiltonJacobi.IsTonelliHamiltonian H θ) (p : EuclideanSpace ℝ (Fin 1)) :
  DifferentiableAt ℝ (PDEBase.HamiltonJacobi.effectiveHamiltonian hH) p ∧
    ∀ (v : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
      (ξ : ℝ → EuclideanSpace ℝ (Fin 1)),
      Continuous v →
        AnalysisBase.Domains.IsPeriodic v →
          PDEBase.HamiltonJacobi.IsCellSolution H p
              (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v →
            PDEBase.HamiltonJacobi.IsBackwardCharacteristic H p
                (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v x ξ →
              ∀ t < 0,
                ‖t⁻¹ • (ξ t - ξ 0) - gradient (PDEBase.HamiltonJacobi.effectiveHamiltonian hH) p‖ ≤
                  1 / -t
```

**Proof record:** [[Backward-Characteristic-Rate-One-Dimension.proof]]

## Lean dependencies

- [[Backward-Characteristic]]
- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Hamiltonian]]
<!-- generated:end -->
