---
type: "definition"
title: "The projected Mather set"
summary: "The projected Mather set M₀ = π(M̃₀), given by its lift: the positions x ∈ ℝⁿ of the points of the lifted Mather set (Definition 7.11)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["projected Mather set", "M₀"]
lean: ["PDEBase.Control.projectedMatherSet"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. The **projected Mather set** of $L$, in the lift, is
the set $\mathcal{M}_0$ of the points $x \in \mathbb{R}^n$ for which some $v \in \mathbb{R}^n$ has $(x, v)$ in the lift of the [[Mather-Set]] of $L$. It is the lift to $\mathbb{R}^n$ of the book's $\pi(\widetilde{\mathcal{M}}_0) \subseteq \mathbb{T}^n$.

## Why it matters

It is a uniqueness set for the cell problem ([[Projected-Mather-Set-Uniqueness]]), solutions are uniformly differentiable on it with Lipschitz gradient ([[Projected-Mather-Set-Second-Difference]], [[Lipschitz-Graph-Theorem]]), and it lies in the projected Aubry set ([[Projected-Mather-Subset-Aubry]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 7.11, `chapter-weakkam.tex`, lines 418–422. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.5.
2. Differences from the book: given by its $\mathbb{Z}^n$-invariant lift in $\mathbb{R}^n$ (owner's decision 1 of 13 December 2026), as the projected Aubry set is ([[Projected-Aubry-Set]]).
3. Vacuity check: nonempty for a [[Periodic-Tonelli-Lagrangian]], as the [[Mather-Set]] is. For $L(x, v) = \frac12\lvert v\rvert^2 + V(x)$ with $V \ge 0$ periodic and vanishing exactly on $\mathbb{Z}^n$, the only Mather measure is $\delta_{([0], 0)}$ and the set is $\mathbb{Z}^n$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.projectedMatherSet`, in `PDEBase.Spec.Control.MatherMeasures`

```lean
PDEBase.Control.projectedMatherSet {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
