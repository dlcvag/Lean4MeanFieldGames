---
type: "definition"
title: "Mesh Cell Diameter"
summary: "The Euclidean diameter of a simplicial cell of a periodic simplicial mesh, defined as the maximum Euclidean distance between pairs of its vertices."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: ["Cell Diameter"]
lean: ["NumericsBase.FiniteElements.Mesh.diam"]
sources: []
authored_by: ["antigravity"]
---

## Statement

Given a [[Periodic-Simplicial-Mesh]] $T$ in dimension $d$ and a cell index $i$, the diameter $h_{K_i}$ of the $i$-th cell is the supremum over all pairs of vertex indices $a, b \in \{0, \dots, d\}$ of the [[Coordinate-Euclidean-Norm]] distance between the corresponding vertices:

$$h_{K_i} = \sup_{a, b \in \{0, \dots, d\}} \lvert v_i(a) - v_i(b) \rvert.$$

## Why it matters

The cell diameter $h_K$ is the local length scale governing finite-element interpolation and inverse inequalities on $K$.

## Proof idea

Defined via `⨆ ab : Fin (d + 1) × Fin (d + 1), euclideanNorm (T.vertex i ab.1 - T.vertex i ab.2)`.

## Fidelity

Because a simplex is the convex hull of its vertices, the maximum Euclidean distance between vertices equals the Euclidean diameter of the cell (proved in `Mesh.euclideanNorm_sub_le_diam`). Matches Ern and Guermond (2021), Chapter 11 (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`). Vacuity check: the index set `Fin (d + 1) × Fin (d + 1)` is finite and nonempty for every $d \in \mathbb{N}$, so `⨆` is a genuine maximum.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.Mesh.diam`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.Mesh.diam {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d)
  (i : Fin T.card) : ℝ
```

## Lean dependencies

- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
