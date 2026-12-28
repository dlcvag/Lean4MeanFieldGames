---
type: "theorem"
title: "The projected Mather set lies in the projected Aubry set"
summary: "For a periodic Tonelli Lagrangian L and c = H̄(0), the projected Mather set is contained in the projected Aubry set (Theorem 7.45)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "mather-theory", "measure-theory", "aubry-set"]
aliases: ["Theorem 7.45 of Tran", "thm: Mather subset Aubry"]
lean: ["PDEBase.Control.projectedMatherSet_subset_projectedAubrySet"]
challenge: "Challenges.PDEBase.Control.MatherMeasures"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-45-MATHER-AUBRY"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then the [[Projected-Mather-Set]] of $L$ is contained in the [[Projected-Aubry-Set]] of $H$ at level $c$:
$$
\mathcal{M}_0 \subseteq \mathcal{A} .
$$

## Why it matters

It relates Mather's dynamical set to the Aubry set defined through the PDE, the vertices $y$ at which $S(\cdot, y)$ solves the cell problem. With [[Projected-Mather-Set-Uniqueness]] it shows that the Aubry set is a uniqueness set too, and it is the starting point of the comparison of the two sets.

## Proof idea

Let $(y, v)$ be in the Mather set. By [[Mather-Set-Calibrated]] the orbit through it is calibrated by every solution. By Poincaré recurrence for a Mather measure $\mu$, $\mu$-almost every point of its support returns arbitrarily close to itself along its orbit; at such a recurrent point $y$, the calibrated orbit segments closed by short segments are loops through $y$ of arbitrarily long duration and arbitrarily small action, so $y$ is in the Aubry set by the loop characterization ([[Projected-Aubry-Set-Loop-Characterization]]). Recurrent points are dense in the support, and the projected Aubry set is closed ([[Projected-Aubry-Set-Compact]]), so the whole projected Mather set is in it.

## Fidelity

1. Tran (2021), Theorem 7.45, label `thm: Mather subset Aubry`, `chapter-weakkam.tex`, lines 1970–1976; proof lines 1979–2005.
2. Differences from the book:
   - The book's proof asserts that a point $y$ of $\mathcal{M}_0$ lies in the $\alpha$-limit set of the backward characteristic from $y$, citing the construction of Theorem 7.9 and Remark 7.10 (line 1985), which concern only the measure built from one characteristic, not every Mather measure. This is a gap in the proof, recorded as the finding `TRAN-THM-7-45-ALPHA-LIMIT` in `paper_registry/Tran2021.toml`; the statement is true, and the proof idea above repairs it with Poincaré recurrence.
   - Both sets are given by their lifts in $\mathbb{R}^n$ (owner's decision 1 of 13 December 2026). The book's level $\overline{H}(0)$ is a number $c$ given by a [[Cell-Constant]] or by a continuous periodic [[Cell-Solution]] at $c$, which forces $c = \overline{H}(0)$ (owner's decision 2 of 13 December 2026). The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$.
3. Vacuity check: both sets are nonempty ([[Mather-Minimization-Flow-Invariant]], [[Projected-Aubry-Set-Nonempty]]). For $L(x, v) = \frac12\lvert v\rvert^2 + V(x)$ with $V \ge 0$ periodic vanishing exactly on $\mathbb{Z}^n$, both are $\mathbb{Z}^n$, proper subsets of $\mathbb{R}^n$, so the inclusion says something. Only the inclusion is claimed, as in the book: in general the projected Aubry set can be larger.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.MatherMeasures`

**Lean:** `PDEBase.Control.projectedMatherSet_subset_projectedAubrySet`, in `PDEBase.Control.MatherMeasures`

```lean
PDEBase.Control.projectedMatherSet_subset_projectedAubrySet {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c) :
  PDEBase.Control.projectedMatherSet L ⊆
    PDEBase.HamiltonJacobi.projectedAubrySet (PDEBase.Control.hamOfTonelli L) c
```

**Proof record:** [[Projected-Mather-Subset-Aubry.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Aubry-Set]]
- [[Projected-Mather-Set]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
