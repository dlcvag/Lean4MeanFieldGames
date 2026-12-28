---
type: "theorem"
title: "Compactness of Mesh Cells"
summary: "Every simplicial cell of a periodic simplicial mesh is compact."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.isCompact_cell"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and every cell index $i$, the [[Mesh-Cell]] $K_i$ is compact in $\mathbb{R}^d$.

## Why it matters

Compactness of cells ensures that continuous functions attain maxima on each cell and that cells are closed and bounded.

## Proof idea

The set of vertices of $K_i$ is finite, hence compact, so its convex hull $K_i$ is compact in the finite-dimensional space $\mathbb{R}^d$.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), which is compact.

No source prints this result; it is a project lemma. The source assumes its cells closed and bounded (Definition 8.4) rather than proving it; here compactness is derived from the cell being the convex hull of its finitely many vertices.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds for every `T : Mesh d` and `i : Fin T.card`, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.isCompact_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.isCompact_cell {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d)
  (i : Fin T.card) : IsCompact (T.cell i)
```

**Proof record:** [[Mesh-Cell-Compact.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
