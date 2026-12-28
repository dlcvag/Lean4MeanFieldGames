---
type: "theorem"
title: "Uniqueness for the discounted cell problem"
summary: "For a periodic coercive Hamiltonian H, p and lambda > 0, the equation lambda v + H(y, p + Dv) = 0 has exactly one bounded continuous viscosity solution on R^n."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $p \in \mathbb{R}^n$ and $\lambda > 0$. There is exactly one function $v : \mathbb{R}^n \to \mathbb{R}$ that is continuous, has bounded range, and is a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda v + H(y, p + Dv) = 0$, that is, of $F(y, r, q) = \lambda r + H(y, p + q)$.

## Why it matters

It makes the book's "the unique solution" $v^\lambda(y, p)$ meaningful on $\mathbb{R}^n$, and it is what the [[Discounted-Cell-Solution]] picks.

## Proof idea

Existence is [[Discounted-Cell-Problem]]: a periodic Lipschitz solution, which is bounded because it is continuous and periodic. For uniqueness, a bounded continuous subsolution is Lipschitz, since coercivity bounds its supergradients; the comparison principle for the discounted equation with one Lipschitz side ([[Static-Viscosity-Comparison-Lipschitz]], after dividing by $\lambda$) then gives $w \le v$ and $v \le w$ for any two bounded continuous solutions.

## Fidelity

1. Tran (2021), Section 4.7, `chapter-periodic.tex`, lines 2429–2434 ("the unique solution to the above"), equation `eq: discount E-p`; the book refers back to the proof of Theorem 4.3, lines 266–299, where uniqueness on the torus comes from Theorem 1.30.
2. Differences from the book:
   - The book solves on $\mathbb{T}^n$, that is, among periodic functions. The Lean states uniqueness among all bounded continuous functions on $\mathbb{R}^n$, with no periodicity asked, which is stronger; existence of a periodic solution is a separate result ([[Discounted-Cell-Problem]]).
   - The book states uniqueness in passing, without a numbered statement.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert^2$, $p = 0$: $v = 0$). The bounded-range hypothesis is a genuine restriction (without it, uniqueness can fail on $\mathbb{R}^n$), and $\lambda > 0$ is assumed. No integral, infimum, supremum or division appears; the differentials are sets.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns lines 2429–2434.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.DiscountedCellEstimates`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
  {lam : ℝ} (hlam : 0 < lam) :
  ∃! v,
    Continuous v ∧
      Bornology.IsBounded (Set.range v) ∧
        PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
          (fun y r q => lam * r + H y (p + q)) v
```

**Proof record:** [[Discounted-Cell-Unique.proof]]

## Lean dependencies

- [[Periodic-Coercive-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
