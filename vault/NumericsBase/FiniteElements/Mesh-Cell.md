---
type: "definition"
title: "Mesh Cell"
summary: "The i-th closed simplicial cell of a periodic simplicial mesh, defined as the simplex hull of its d + 1 vertices."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: ["Simplicial Cell"]
lean: ["NumericsBase.FiniteElements.Mesh.cell"]
sources: []
authored_by: ["antigravity"]
---

## Statement

Given a [[Periodic-Simplicial-Mesh]] $T$ in dimension $d$ and a cell index $i \in \{0, \dots, T.\operatorname{card} - 1\}$, the $i$-th closed simplicial cell $K_i$ of $T$ is the [[Simplex-Hull]] of the vertices of cell $i$:

$$K_i = \operatorname{simplexHull}(v_i) = \operatorname{conv}\{v_i(0), \dots, v_i(d)\} \subseteq \mathbb{R}^d.$$

## Why it matters

Provides the standard notation $K_i$ for individual elements of a triangulation when stating elementwise geometry, integration, and interpolation estimates.

## Proof idea

Direct definition `simplexHull (T.vertex i)`.

## Fidelity

Matches Ern and Guermond (2021), Chapter 7 (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`). Vacuity check: well-defined for every valid cell index $i : \mathrm{Fin}\; T.\mathrm{card}$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.Mesh.cell`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.Mesh.cell {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d)
  (i : Fin T.card) : Set (Fin d → ℝ)
```

## Lean dependencies

- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
