---
type: "theorem"
title: "Rate |t|^(-1/2) for the average velocity of backward characteristics"
summary: "If Hbar has a second-order expansion at p with gradient g, then there is C with |(xi(t) - xi(0))/t - g| <= C |t|^(-1/2) for all t < 0, for every backward characteristic xi of every cell solution at p."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BackwardCharacteristicsRate"
task: "TRAN-THM-6-17"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] that is a [[Tonelli-Hamiltonian]], with [[Effective-Hamiltonian]] $\overline{H}$, and let $p \in \mathbb{R}^n$. Assume that $\overline{H}$ has a second-order expansion at $p$: there are $g \in \mathbb{R}^n$ and a bilinear form $A$ with
$$\overline{H}(q) - \overline{H}(p) - g \cdot (q - p) - \tfrac12 A(q - p, q - p) = o(\lvert q - p \rvert^2) \quad (q \to p).$$
Then there is $C$ such that for every continuous [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] [[Cell-Solution|solution]] $v$ of the cell problem $H(y, p + Dv) = \overline{H}(p)$, every point $x$ and every [[Backward-Characteristic]] $\xi$ of $v$ from $x$ at level $\overline{H}(p)$,
$$\Big\lvert \frac{\xi(t) - \xi(0)}{t} - g \Big\rvert \le \frac{C}{\lvert t \rvert^{1/2}} \qquad \text{for all } t < 0.$$
(The vector $g$ is $D\overline{H}(p)$.)

## Why it matters

It quantifies the qualitative convergence of $\xi(t)/t$ to $D\overline{H}(p)$ (Corollary 6.13 of the book). Since $\overline{H}$ is convex, it has such an expansion almost everywhere, and the rate feeds the upper bound $C_p \sqrt{t\varepsilon}$ of Theorem 6.19.

## Proof idea

Comparing the calibration along $\xi$ at $p$ with the action inequality ([[Action-Inequality-Lipschitz-Curves]]) at $\tilde p$ gives $\overline{H}(\tilde p) - \overline{H}(p) \ge (\tilde p - p) \cdot \frac{\xi(t) - \xi(0)}{t} - \frac{C}{\lvert t \rvert}$ for $\tilde p \in B(p, 1)$. The expansion bounds the left side by $g \cdot (\tilde p - p) + C \lvert \tilde p - p \rvert^2$. With $w = \frac{\xi(t) - \xi(0)}{t} - g$, choose $\tilde p = p + \lvert t \rvert^{-1/2} w / \lvert w \rvert$ for $t < -1$; for $-1 \le t < 0$ the bound follows from $\lvert \xi' \rvert \le C$. Every constant is uniform in $v$, $x$ and $\xi$: cell solutions at $p$ have a common Lipschitz bound by coercivity, hence a common bound on their oscillation and on the velocity of their backward characteristics.

## Fidelity

1. Tran (2021), Theorem 6.17 (`thm: quantitative large time average of backward characteristics`), `chapter-convextorus.tex`, statement lines 845–854, proof lines 857–881.
2. Misprint: the book prints $\xi(t)/t$ in the bound. For $\xi(0) \ne 0$ that bound cannot hold as $t \to 0^-$, since $\lvert \xi(t)/t \rvert$ grows like $\lvert \xi(0) \rvert / \lvert t \rvert$, faster than $\lvert t \rvert^{-1/2}$. The proof bounds $(\xi(t) - \xi(0))/t$, and the statement uses it (row 50 of `paper_registry/misprints/Tran2021.md`). For $t \to -\infty$ the two forms differ by $O(1/\lvert t \rvert)$.
3. Differences from the book: "twice differentiable at $p$" is read as the second-order expansion that Alexandrov's theorem gives, which the book invokes before the theorem (line 840); it is weaker than Fréchet differentiability of $D\overline{H}$ at $p$, so the statement is at least as strong. The book's $v \in \mathrm{Lip}(\mathbb{T}^n)$ is a continuous periodic solution, which is Lipschitz by coercivity. The book's constant depends on $H$, $\overline{H}$ and $p$ only, so it is chosen before $v$, $x$ and $\xi$; it may depend on the expansion data $g$ and $A$, which $\overline{H}$ and $p$ determine.
4. Vacuity check: the hypotheses can be met ($H = \frac12 \lvert q \rvert^2$, $v = 0$, $\xi(t) = x + tp$, $\overline{H}(q) = \frac12 \lvert q \rvert^2$, $g = p$). Division by $t$ is only for $t < 0$; the little-o is Mathlib's, with no junk value. The backward characteristic carries the integrability of the action.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BackwardCharacteristicsRate`

**Lean:** `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder`, in `PDEBase.HamiltonJacobi.BackwardCharacteristicsRate`

```lean
PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder {n : ℕ} {θ : ℝ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hT : PDEBase.HamiltonJacobi.IsTonelliHamiltonian H θ) {p g : EuclideanSpace ℝ (Fin n)}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  (h2 :
    (fun q =>
        PDEBase.HamiltonJacobi.effectiveHamiltonian hH q -
              PDEBase.HamiltonJacobi.effectiveHamiltonian hH p -
            inner ℝ g (q - p) -
          1 / 2 * (A (q - p)) (q - p)) =o[nhds p]
      fun q => ‖q - p‖ ^ 2) :
  ∃ C,
    ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v →
        AnalysisBase.Domains.IsPeriodic v →
          PDEBase.HamiltonJacobi.IsCellSolution H p
              (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v →
            PDEBase.HamiltonJacobi.IsBackwardCharacteristic H p
                (PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) v x ξ →
              ∀ t < 0, ‖t⁻¹ • (ξ t - ξ 0) - g‖ ≤ C / √(-t)
```

**Proof record:** [[Backward-Characteristic-Rate.proof]]

## Lean dependencies

- [[Backward-Characteristic]]
- [[Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Hamiltonian]]
<!-- generated:end -->
