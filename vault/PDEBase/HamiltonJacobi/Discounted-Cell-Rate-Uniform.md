---
type: "theorem"
title: "Rate of the discounted approximation, uniformly for p in a ball"
summary: "If H(y, .) is C-Lipschitz for every y, then for every R there is K >= 0 such that |lambda w(y) + Hbar(p)| <= K lambda for all p with |p| <= R, all lambda > 0 and every bounded continuous solution w of lambda w + H(y, p + Dw) = 0; in particular for the discounted cell solution."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform", "PDEBase.HamiltonJacobi.exists_discountedCellSolution_rate_uniform"]
challenge: "Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] with [[Effective-Hamiltonian]] $\overline{H}$, $C \ge 0$, and suppose that $q \mapsto H(y, q)$ is $C$-Lipschitz for every $y \in \mathbb{R}^n$. Let $R \in \mathbb{R}$.

1. There is $K \ge 0$ such that for every $p$ with $\lVert p \rVert \le R$, every $\lambda > 0$ and every continuous $w : \mathbb{R}^n \to \mathbb{R}$ with bounded range that is a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda w + H(y, p + Dw) = 0$,
$$
\lvert \lambda w(y) + \overline{H}(p) \rvert \le K \lambda \qquad \text{for all } y \in \mathbb{R}^n.
$$
2. In particular there is $K \ge 0$ such that $\lvert \lambda v^\lambda(y, p) + \overline{H}(p) \rvert \le K \lambda$ for all $\lVert p \rVert \le R$, $\lambda > 0$ and $y$, where $v^\lambda$ is the [[Discounted-Cell-Solution]].

$K$ is chosen before $p$, $\lambda$, $w$ and $y$.

## Why it matters

This is Lemma 4.38 (ii): the rate of [[Discounted-Approximation-Rate]], with one constant for all $p$ in a ball. Uniformity in $p$ is what the rate of convergence results of Section 4.7 need, where $p$ is a gradient that varies.

## Proof idea

The book's proof. For $\lVert p \rVert \le R$, take a continuous periodic cell solution $v$ at level $\overline{H}(p)$ ([[Effective-Hamiltonian-Characterization]]). Since $\overline{H}$ is $C$-Lipschitz, $\overline{H}(p) \le \overline{H}(0) + CR$, and coercivity bounds the gradients of $v$ by a constant depending only on $R$. Normalizing $v$ by $v(0)$ and using periodicity bounds $\lvert v \rvert$ by a constant $K_2(R)$. Then $v - \overline{H}(p)/\lambda \pm K_2(R)$ are a super- and a subsolution of the discounted equation, and comparison gives $\lvert \lambda w + \overline{H}(p) \rvert \le 2K_2(R)\lambda$. Part 2 is part 1 with [[Discounted-Cell-Solution-Characterization]].

## Fidelity

1. Tran (2021), Lemma 4.38 (ii), label `lem: estimates for discount E-p`, `chapter-periodic.tex`, statement lines 2448–2452, proof lines 2468–2487; the Lipschitz hypothesis is `eq: Lipschitz in p of H`, lines 2420–2423.
2. Differences from the book:
   - The book states (ii) for $p$ in the open ball $B(0, R)$ and $R > 0$; the Lean uses the closed ball and any real $R$, which is stronger (for $R < 0$ the ball is empty and the statement holds trivially).
   - The book's constant is $C(R) > 0$; the Lean's is $K \ge 0$. Both are independent of $\lambda$.
   - Part 1 is stated for every bounded continuous solution on $\mathbb{R}^n$, not only for the periodic $v^\lambda$; since there is only one ([[Discounted-Cell-Unique]]), the statements agree, and part 2 is the book's form.
   - The book normalizes the cell solution by $\min v = 0$ and bounds the oscillation by $\sqrt{n}\,\lVert Dv \rVert_\infty$; the proof normalizes by $v(0)$ instead, which gives the same kind of bound. This is a proof detail and does not change the statement.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert$, $C = 1$, where $\overline{H}(p) = \lVert p \rVert$ and $w = -\lVert p \rVert/\lambda$ is the solution, so $K = 0$ works). $K$ is chosen before $p$ and $\lambda$, so the uniformity is real. $\overline{H}(p)$ is a genuine cell constant. No integral, infimum, supremum or division appears; the differentials are sets.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Lemma 4.38.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) {C : NNReal}
  (hLip : ∀ (y : EuclideanSpace ℝ (Fin n)), LipschitzWith C (H y)) (R : ℝ) :
  ∃ K,
    0 ≤ K ∧
      ∀ p ∈ Metric.closedBall 0 R,
        ∀ (lam : ℝ),
          0 < lam →
            ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ),
              Continuous w →
                Bornology.IsBounded (Set.range w) →
                  PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
                      (fun y r q => lam * r + H y (p + q)) w →
                    ∀ (y : EuclideanSpace ℝ (Fin n)),
                      |lam * w y + PDEBase.HamiltonJacobi.effectiveHamiltonian hH p| ≤ K * lam
```

**Proof record:** [[Discounted-Cell-Rate-Uniform.proof]]

## Lean dependencies

- [[Discounted-Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
