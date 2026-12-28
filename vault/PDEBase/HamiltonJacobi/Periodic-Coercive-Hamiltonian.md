---
type: "definition"
title: "Periodic coercive Hamiltonian (standing assumptions of Chapter 4)"
summary: "A Hamiltonian H(y, p) on R^n x R^n that is continuous, invariant under integer translations of y, and tends to plus infinity as the norm of p does, uniformly in y."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $(y, p) \mapsto H(y, p)$. The function $H$ is a **periodic coercive Hamiltonian** if the following three conditions hold.

1. (Continuity) $H$ is continuous on $\mathbb{R}^n \times \mathbb{R}^n$, jointly in $(y, p)$.
2. (Periodicity) $H(y + k, p) = H(y, p)$ for every $k \in \mathbb{Z}^n$ and all $y, p \in \mathbb{R}^n$.
3. (Uniform coercivity) For every $M \in \mathbb{R}$ there is $R \in \mathbb{R}$ such that $H(y, p) \ge M$ for every $y \in \mathbb{R}^n$ and every $p$ with $\lVert p \rVert \ge R$.

The constructor of the structure bundles the three facts.

## Why it matters

These are the standing assumptions of the periodic homogenization chapter. Under them the cell problem ([[Cell-Solution]]) has exactly one constant ([[Cell-Constant]], [[Cell-Problem-Existence]]), which defines the [[Effective-Hamiltonian]], and almost every result of the chapter takes this predicate as its hypothesis.

## Behaviour

The norm is the Euclidean norm of $\mathbb{R}^n$. Nothing is asked of $p \mapsto H(y, p)$ beyond continuity: $H$ need not be convex or Lipschitz in $p$. Example: $H(y, p) = \tfrac12 \lVert p \rVert^2 - V(y)$ with $V$ continuous and $\mathbb{Z}^n$-periodic satisfies all three conditions (given $M$, take $R = \sqrt{2(M + \max V)}$ when $M + \max V \ge 0$, and $R = 0$ otherwise); this is `isPeriodicCoerciveHamiltonian_half_sq_sub` of [[Effective-Hamiltonian-Mechanical-Minimum]]. The function $H(y, p) = -\lVert p \rVert$ is continuous and periodic but not coercive. When $n = 0$ every continuous $H$ qualifies, since $p = 0$ is the only point and $R = 1$ makes condition 3 vacuous.

## Fidelity

1. Tran (2021), the basic assumptions of Chapter 4, labels `H periodic` and `H coercive`, `chapter-periodic.tex`, lines 68–77.
2. Differences from the book:
   - The book's two assumptions are periodicity in $y$ and uniform coercivity; continuity of $H$ is the book's standing regularity in the chapter. The Lean bundles all three into one predicate, so every Lean result of the chapter assumes continuity.
   - The torus $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ is not used: a function on $\mathbb{T}^n$ is a $\mathbb{Z}^n$-periodic function on $\mathbb{R}^n$, here and in every note of the chapter. An integer vector $k$ acts as the point of $\mathbb{R}^n$ with coordinates $k_i$.
   - The limit "$H(y, p) \to +\infty$ as $|p| \to \infty$ uniformly in $y$" is written in its $M$–$R$ form, which is the same condition.
3. Vacuity check: the predicate is satisfiable (the examples in Behaviour), and it is not trivially true ($-\lVert p \rVert$ fails it). No derivative, integral, infimum, supremum or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns these assumptions.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.CellProblem`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
