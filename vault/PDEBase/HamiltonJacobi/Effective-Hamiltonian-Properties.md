---
type: "theorem"
title: "Bounds, coercivity, continuity and Lipschitz bounds for the effective Hamiltonian"
summary: "The effective Hamiltonian lies between the minimum and the maximum of H(., p), is coercive and continuous, and is Lipschitz, globally or on balls, when H is Lipschitz in p."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_coercive", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzOnWith_effectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $\overline{H}$ its [[Effective-Hamiltonian]].

1. (Rough bounds) For every $p$, $\inf_{y \in \mathbb{R}^n} H(y, p) \le \overline{H}(p) \le \sup_{y \in \mathbb{R}^n} H(y, p)$.
2. (Coercivity) For every $M \in \mathbb{R}$ there is $R \in \mathbb{R}$ with $\overline{H}(p) \ge M$ whenever $\lVert p \rVert \ge R$.
3. (Continuity) $\overline{H}$ is continuous on $\mathbb{R}^n$.
4. (Global Lipschitz bound) If $C \ge 0$ and $p \mapsto H(y, p)$ is $C$-Lipschitz for every $y$, then $\overline{H}$ is $C$-Lipschitz.
5. (Lipschitz on balls) If for every $R \in \mathbb{R}$ there is $L \ge 0$ such that $p \mapsto H(y, p)$ is $L$-Lipschitz on the closed ball $\overline{B}(0, R)$ for every $y$, then for every $\rho \in \mathbb{R}$ there is $L' \ge 0$ such that $\overline{H}$ is $L'$-Lipschitz on $\overline{B}(0, \rho)$.

## Why it matters

Continuity and coercivity make $u_t + \overline{H}(Du) = 0$ an equation of the kind treated in Chapter 1, and the Lipschitz bound gives it a comparison principle ([[Periodic-Homogenization-Cauchy]]). The rough bounds locate $\overline{H}$.

## Proof idea

As in the book. A periodic cell solution $v$ attains its maximum at some $x_0$, where $0$ is a supergradient, so $H(x_0, p) \le \overline{H}(p)$; at a minimum point $0$ is a subgradient, which gives the upper bound. Coercivity follows from the lower bound. For the Lipschitz bounds a perturbation lemma is proved: if $H(y, q + z) \le H(y, p + z) + a$ whenever $H(y, p + z) \le \overline{H}(p) + 1$, then $\overline{H}(q) \le \overline{H}(p) + a$; its proof lowers the discounted solution at $p$ by $a/\lambda$ to get a subsolution at $q$, compares, and lets $\lambda \to 0$ with [[Discounted-Approximation-Rate]]. Parts 4 and 5 are the two cases. Continuity is by compactness: along $p_k \to p$ the normalized cell solutions at $p_k$ are equi-Lipschitz, the Arzelà–Ascoli theorem gives a limit, and stability identifies its constant as $\overline{H}(p)$.

## Fidelity

1. Tran (2021): the rough bounds, label `eq: rough bounds for H bar`, `chapter-periodic.tex`, lines 682–684 (part (a) of the proof of Theorem 4.9); coercivity and continuity, Theorem 4.9, label `coninuity & coercivity`, statement lines 656–661, proof lines 668–706; the Lipschitz bound, Theorem 4.9, proof part (c), lines 708–729; Lipschitz on balls, Corollary 4.10, label `cor: H bar locally Lip`, lines 734–738.
2. Differences from the book:
   - The book says that $\overline{H}$ is Lipschitz when $H$ is Lipschitz in $p$; the Lean proves it with the same constant $C$, which is what the book's proof gives.
   - Corollary 4.10's "locally Lipschitz, uniformly in $y$" and "locally Lipschitz" are written with closed balls centred at $0$ of every radius, which is equivalent. The book calls it immediate from part (c); the Lean restricts the perturbation lemma to the region $H(y, p + z) \le \overline{H}(p) + 1$, where the supergradients lie.
   - The rough bounds use $\inf$ and $\sup$ over $\mathbb{R}^n$ for the book's $\min$ and $\max$ over $\mathbb{T}^n$; by periodicity and continuity these are attained.
   - Coercivity "$\overline{H}(p) \to \infty$" is written in the $M$–$R$ form.
   - The book's proof of continuity normalizes the cell solutions by $\min v_k = 0$ and assumes $\overline{H}(p_k)$ converges; the Lean normalizes by $v_k(0) = 0$ and extracts subsequences. Both normalizations work, since the $v_k$ are equi-Lipschitz and periodic.
3. Vacuity check: satisfiable ($H(y, p) = \lVert p \rVert^2$ for parts 1 to 3 and 5; $H(y, p) = \lVert p \rVert$ for part 4). In part 1, $y \mapsto H(y, p)$ is continuous and periodic, so its range is bounded and $\inf$ and $\sup$ are genuine, not the junk value of an unbounded set. In part 5 a ball of negative radius is empty, which makes those cases trivial but harmless. $\overline{H}$ is a genuine cell constant ([[Effective-Hamiltonian-Characterization]]). No integral, derivative or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.9 or Corollary 4.10. The label `coninuity & coercivity` is quoted as printed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonian`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
  ⨅ y, H y p ≤ PDEBase.HamiltonJacobi.effectiveHamiltonian hH p ∧
    PDEBase.HamiltonJacobi.effectiveHamiltonian hH p ≤ ⨆ y, H y p
```

**Proof record:** [[Effective-Hamiltonian-Properties.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
