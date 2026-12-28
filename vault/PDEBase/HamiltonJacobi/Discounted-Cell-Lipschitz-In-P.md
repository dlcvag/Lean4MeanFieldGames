---
type: "theorem"
title: "Lipschitz dependence of the discounted cell solution on p"
summary: "If H(y, .) is C-Lipschitz for every y, bounded continuous solutions w_p, w_q of lambda w + H(y, p + Dw) = 0 and lambda w + H(y, q + Dw) = 0 satisfy lambda |w_p - w_q| <= C |p - q|; in particular for the discounted cell solutions."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.discounted_lipschitz_in_p", "PDEBase.HamiltonJacobi.discountedCellSolution_lipschitz_in_p"]
challenge: "Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $C \ge 0$, and suppose that $q \mapsto H(y, q)$ is $C$-Lipschitz for every $y \in \mathbb{R}^n$. Let $\lambda > 0$ and $p, q \in \mathbb{R}^n$.

1. If $w_p, w_q : \mathbb{R}^n \to \mathbb{R}$ are continuous with bounded range, $w_p$ is a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda w + H(y, p + Dw) = 0$ and $w_q$ one of $\lambda w + H(y, q + Dw) = 0$, then
$$
\lambda \lvert w_p(y) - w_q(y) \rvert \le C \lVert p - q \rVert \qquad \text{for all } y \in \mathbb{R}^n.
$$
2. In particular, for the [[Discounted-Cell-Solution]], $\lambda \lvert v^\lambda(y, p) - v^\lambda(y, q) \rvert \le C \lVert p - q \rVert$ for all $y$.

## Why it matters

This is Lemma 4.38 (i). Letting $\lambda \to 0$ gives the Lipschitz bound $\lvert \overline{H}(p) - \overline{H}(q) \rvert \le C \lVert p - q \rVert$ of the [[Effective-Hamiltonian]], already stated in [[Effective-Hamiltonian-Properties]]. It is one of the estimates of the rate of convergence results of Section 4.7.

## Proof idea

The book's proof. By the Lipschitz bound on $H$, $w_q + C\lVert p - q \rVert/\lambda$ is a supersolution and $w_q - C\lVert p - q \rVert/\lambda$ a subsolution of the equation at $p$. A bounded continuous solution is Lipschitz (coercivity bounds its supergradients), so the comparison principle for the discounted equation with one Lipschitz side ([[Static-Viscosity-Comparison-Lipschitz]]) applies both ways and gives $\lvert w_p - w_q \rvert \le C \lVert p - q \rVert / \lambda$. Part 2 is part 1 with [[Discounted-Cell-Solution-Characterization]].

## Fidelity

1. Tran (2021), Lemma 4.38 (i), label `lem: estimates for discount E-p`, `chapter-periodic.tex`, statement lines 2443–2447, proof lines 2459–2466; the Lipschitz hypothesis is `eq: Lipschitz in p of H`, lines 2420–2423.
2. Differences from the book:
   - The book's constant is "$C > 0$ independent of $\lambda$"; its proof shows it is the Lipschitz constant of $H$ in $p$, and the Lean states it so, with $C \ge 0$.
   - Part 1 is stated for any bounded continuous solutions on $\mathbb{R}^n$, not only for the periodic $v^\lambda$; since there is only one ([[Discounted-Cell-Unique]]), the statements agree, and part 2 is the book's form.
   - The "in particular" bound on $\overline{H}$ is not restated here; it is `lipschitzWith_effectiveHamiltonian` ([[Effective-Hamiltonian-Properties]]), Theorem 4.9 (c).
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert$, $C = 1$: the solutions are the constants $w_p = -\lVert p \rVert/\lambda$ and $w_q = -\lVert q \rVert/\lambda$, and the inequality is then the triangle inequality). The hypotheses are periodicity, coercivity and a global Lipschitz bound in $q$, which hold together, for example for $H(y, q) = \lVert q \rVert - V(y)$ with $V$ continuous and periodic. $\lambda > 0$ is assumed. No integral, infimum, supremum or division appears; the differentials are sets.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Lemma 4.38.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.discounted_lipschitz_in_p`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.discounted_lipschitz_in_p {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) {C : NNReal}
  (hLip : ∀ (y : EuclideanSpace ℝ (Fin n)), LipschitzWith C (H y)) {lam : ℝ} (hlam : 0 < lam)
  {p q : EuclideanSpace ℝ (Fin n)} {wp wq : EuclideanSpace ℝ (Fin n) → ℝ} (hwp_cont : Continuous wp)
  (hwp_bdd : Bornology.IsBounded (Set.range wp))
  (hwp :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun y r q' => lam * r + H y (p + q'))
      wp)
  (hwq_cont : Continuous wq) (hwq_bdd : Bornology.IsBounded (Set.range wq))
  (hwq :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun y r q' => lam * r + H y (q + q'))
      wq)
  (y : EuclideanSpace ℝ (Fin n)) : lam * |wp y - wq y| ≤ ↑C * ‖p - q‖
```

**Proof record:** [[Discounted-Cell-Lipschitz-In-P.proof]]

## Lean dependencies

- [[Discounted-Cell-Solution]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
