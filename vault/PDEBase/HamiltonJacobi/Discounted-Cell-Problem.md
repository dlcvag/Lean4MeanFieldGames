---
type: "theorem"
title: "The discounted cell problem with bounds uniform in the discount"
summary: "For a periodic coercive Hamiltonian and p, each equation lambda v + H(y, p + Dv) = 0 with lambda > 0 has a periodic Lipschitz viscosity solution, with lambda v bounded and the Lipschitz constant independent of lambda."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_solution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CellProblemExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $p \in \mathbb{R}^n$. There are $C_0 \in \mathbb{R}$ and $K \ge 0$ such that for every $\lambda > 0$ there is $v : \mathbb{R}^n \to \mathbb{R}$ with

1. $v$ continuous and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]],
2. $v$ $K$-Lipschitz,
3. $\lvert \lambda v(y) \rvert \le C_0$ for every $y$, and
4. $v$ a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $\lambda v + H(y, p + Dv) = 0$, that is, of $F(y, r, q) = \lambda r + H(y, p + q) = 0$.

The constants $C_0$ and $K$ depend on $H$ and $p$, not on $\lambda$: they are chosen before $\lambda$.

## Why it matters

This is the discounted approximation of the cell problem, the first step of the existence proof ([[Cell-Problem-Existence]]): bounds independent of $\lambda$ allow a compactness argument as $\lambda \to 0$. It also gives the rate in [[Discounted-Approximation-Rate]].

## Proof idea

Dividing by $\lambda$ gives $v + G(y, Dv) = 0$ with $G(y, q) = H(y, p + q)/\lambda$, a [[Coercive-Static-Hamiltonian]] (bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ by periodicity and compactness of the unit cube). Perron's method and the comparison for a Lipschitz solution ([[Perron-Static-Viscosity-Solution]], [[Perron-Static-Uniqueness]]) give a unique bounded continuous solution. Its translates by integer vectors solve the same equation, so by uniqueness it is periodic. The bound on $\lvert \lambda v \rvert$ is the sup bound for the static equation ([[Static-Viscosity-Sup-Bound]]), and the Lipschitz constant comes from supergradients: coercivity at level $C_0 + 1$ gives a radius $R$, independent of $\lambda$, that bounds them.

## Fidelity

1. Tran (2021), proof of Theorem 4.3, the discounted problem labelled `discounted lambda - proof of cell problem`, `chapter-periodic.tex`, lines 266–299. It is a step of a proof, not a numbered item.
2. Differences from the book:
   - The book works on the torus and quotes Theorem 1.30 for $H(y, p + q)/\lambda$; the Lean states the result on $\mathbb{R}^n$ with a periodic solution, and makes the division by $\lambda$ explicit.
   - Existence, periodicity, the bound on $\lambda v$ and the Lipschitz bound are collected in one statement. The uniqueness of the bounded continuous solution is used in the proof and is not stated.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert^2$, $p = 0$: $v = 0$ for every $\lambda$, with $C_0 = 0$ and $K = 0$). The quantifier order puts $C_0$ and $K$ before $\lambda$, so the uniformity is real. No integral, infimum, supremum or division by a possibly zero quantity appears in the statement, and the differentials are sets.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns lines 266–299.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblemExistence`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_solution`, in `PDEBase.HamiltonJacobi.CellProblemExistence`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_solution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
  ∃ C₀ K,
    ∀ (lam : ℝ),
      0 < lam →
        ∃ v,
          Continuous v ∧
            AnalysisBase.Domains.IsPeriodic v ∧
              LipschitzWith K v ∧
                (∀ (y : EuclideanSpace ℝ (Fin n)), |lam * v y| ≤ C₀) ∧
                  PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
                    (fun y r q => lam * r + H y (p + q)) v
```

**Proof record:** [[Discounted-Cell-Problem.proof]]

## Lean dependencies

- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
