---
type: "theorem"
title: "Rate 1/|t| for the average velocity of backward characteristics where Hbar is affine"
summary: "If Hbar is affine with gradient g near p, then there is C with |(xi(t) - xi(0))/t - g| <= C/|t| for all t < 0, for every backward characteristic xi of every cell solution at p."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_affine"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BackwardCharacteristicsRate"
task: "TRAN-COR-6-18"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] that is a [[Tonelli-Hamiltonian]], with [[Effective-Hamiltonian]] $\overline{H}$, and let $p \in \mathbb{R}^n$. Assume that $\overline{H}$ is affine near $p$: there are $r > 0$ and $g$ with $\overline{H}(q) = \overline{H}(p) + g \cdot (q - p)$ for $\lvert q - p \rvert < r$. Then there is $C$ such that for every continuous [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] [[Cell-Solution|solution]] $v$ of the cell problem $H(y, p + Dv) = \overline{H}(p)$, every point $x$ and every [[Backward-Characteristic]] $\xi$ of $v$ from $x$ at level $\overline{H}(p)$,
$$\Big\lvert \frac{\xi(t) - \xi(0)}{t} - g \Big\rvert \le \frac{C}{\lvert t \rvert} \qquad \text{for all } t < 0.$$

## Why it matters

On flat pieces of $\overline{H}$ the average velocity converges at the optimal rate, which gives the optimal rate $O(\varepsilon)$ of homogenization at such points through [[Optimal-Rate-From-Characteristics]].

## Proof idea

As for [[Backward-Characteristic-Rate]], with $\overline{H}(\tilde p) - \overline{H}(p) = g \cdot (\tilde p - p)$ on $B(p, r)$: then $\frac{C}{\lvert t \rvert} \ge (\tilde p - p) \cdot w$ with $w = \frac{\xi(t) - \xi(0)}{t} - g$, and $\tilde p = p + \frac{r}{2} w / \lvert w \rvert$, inside the open ball, gives $\lvert w \rvert \le 2C / (r \lvert t \rvert)$ for $t < -1$; for $-1 \le t < 0$ the bound follows from $\lvert \xi' \rvert \le C$. The constants are uniform in $v$, $x$ and $\xi$, as in [[Backward-Characteristic-Rate]].

## Fidelity

Tran (2021), Corollary 6.18 (`cor: quantitative large time average of backward characteristics`), `chapter-convextorus.tex`, statement lines 883–892, proof lines 895–918. Differences: "linear in a neighborhood of $p$" means affine, as the proof shows. The book's constant depends on $H$, $\overline{H}$ and $p$ only, so it is chosen before $v$, $x$ and $\xi$. The book prints $\xi(t)/t$ for $x \in \mathbb{T}^n$, that is for $x$ in the unit cube $[0, 1]^n$; here $x \in \mathbb{R}^n$ is any lift, and the printed quotient admits no constant uniform over lifts, since $\xi + k$ is a backward characteristic from $x + k$ for every $k \in \mathbb{Z}^n$. The statement uses the centered quotient $(\xi(t) - \xi(0))/t$, which the proof bounds (lines 899–915). The two forms are equivalent: for $x$ in the unit cube they differ by $\lvert \xi(0)/t \rvert \le \sqrt{n}/\lvert t \rvert$, and the centered quotient does not change under integer translations. This is a reading of $x \in \mathbb{T}^n$, not a misprint.

Vacuity check: the hypotheses can be met: for $H(y, q) = \frac12 \lvert q \rvert^2 - V(y)$ with $V$ of class $C^2$ vanishing only on a set compactly inside the open cell, $\overline{H}$ has a flat part at its minimum (Theorem 4.23 of the book), and $p$ in its interior with $g = 0$ qualifies; for $H = \frac12 \lvert q \rvert^2$ no $p$ does, since $\overline{H}$ is strictly convex. Division by $t$ is only for $t < 0$; no junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BackwardCharacteristicsRate`

**Lean:** `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_affine`, in `PDEBase.HamiltonJacobi.BackwardCharacteristicsRate`

```lean
PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_affine {n : ℕ} {θ : ℝ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hT : PDEBase.HamiltonJacobi.IsTonelliHamiltonian H θ) {p g : EuclideanSpace ℝ (Fin n)}
  (haff :
    ∃ r > 0,
      ∀ q ∈ Metric.ball p r,
        PDEBase.HamiltonJacobi.effectiveHamiltonian hH q =
          PDEBase.HamiltonJacobi.effectiveHamiltonian hH p + inner ℝ g (q - p)) :
  ∃ C,
    ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v →
        AnalysisBase.Domains.IsPeriodic v →
          PDEBase.HamiltonJacobi.IsCellSolution H p
              (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v →
            PDEBase.HamiltonJacobi.IsBackwardCharacteristic H p
                (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v x ξ →
              ∀ t < 0, ‖t⁻¹ • (ξ t - ξ 0) - g‖ ≤ C / -t
```

**Proof record:** [[Backward-Characteristic-Rate-Affine.proof]]

## Lean dependencies

- [[Backward-Characteristic]]
- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Hamiltonian]]
<!-- generated:end -->
