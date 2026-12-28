---
type: "definition"
title: "The Mather set"
summary: "The Mather set M̃₀ is the closure of the union of the supports of all Mather measures of L, a subset of 𝕋ⁿ × ℝⁿ, and is also given by its lift to ℝⁿ × ℝⁿ (Definition 7.11)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory"]
aliases: ["Mather set", "M̃₀"]
lean: ["PDEBase.Control.matherSetTorus", "PDEBase.Control.matherSet"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. The **Mather set** of $L$ on $\mathbb{T}^n \times \mathbb{R}^n$ ([[Torus-Phase-Space]]) is
$$
\widetilde{\mathcal{M}}_0 = \overline{\bigcup_{\mu} \operatorname{spt} \mu},
$$
the closure of the union of the supports of all [[Mather-Measure]]s $\mu$ of $L$. Its **lift** is the set of $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$ whose projection $([x], v)$ lies in $\widetilde{\mathcal{M}}_0$.

## Why it matters

On the Mather set the dynamics and the PDE meet: every solution of the cell problem is calibrated along the orbits through it ([[Mather-Set-Calibrated]]), it lies in the energy level $\overline{H}(0)$ ([[Mather-Set-Energy-Level]]), and it is a Lipschitz graph over its projection ([[Lipschitz-Graph-Theorem]], [[Projected-Mather-Set]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 7.11, `chapter-weakkam.tex`, lines 411–423. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.5; owner's decision 1 of 13 December 2026 gives sets in the lift.
2. Differences from the book: the book's set lives in $\mathbb{T}^n \times \mathbb{R}^n$; the statements use the lift, a subset of $\mathbb{R}^n \times \mathbb{R}^n$ invariant under integer translations of $x$, so that points can be fed to periodic functions on $\mathbb{R}^n$ and to the flow on $\mathbb{R}^n \times \mathbb{R}^n$. The support is Mathlib's support of a measure, the set of points all of whose neighbourhoods have positive measure.
3. Vacuity check: for a [[Periodic-Tonelli-Lagrangian]] the set is nonempty, since a Mather measure exists ([[Mather-Minimization-Flow-Invariant]]) and a probability measure on a second countable space has nonempty support. For $L(x, v) = \frac12\lvert v\rvert^2$ it is $\mathbb{T}^n \times \{0\}$, a proper subset.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.matherSetTorus`, in `PDEBase.Spec.Control.MatherMeasures`

```lean
PDEBase.Control.matherSetTorus {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Set (PDEBase.Control.TorusPhase n)
```

## Lean dependencies

- [[Torus-Phase-Space]]
<!-- generated:end -->
