---
type: "theorem"
title: "Null Measure of Mesh Cell Frontiers"
summary: "The topological frontier of every simplicial cell in a periodic simplicial mesh has d-dimensional Lebesgue measure zero."
tags: ["analysis", "finite-elements", "meshes", "measure-theory", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.volume_frontier_cell"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and every cell index $i$, the topological frontier $\partial K_i$ of the [[Mesh-Cell]] $K_i$ has $d$-dimensional Lebesgue measure zero:

$$\operatorname{vol}(\partial K_i) = 0.$$

## Why it matters

Because cell boundaries have measure zero, overlapping faces between adjacent cells do not affect Lebesgue or Bochner integrals over $[0, 1]^d$.

## Proof idea

The frontier of a nondegenerate $d$-simplex is contained in the union of its $d + 1$ facet hyperplanes (each a proper affine subspace of $\mathbb{R}^d$), and every proper affine subspace of $\mathbb{R}^d$ has Lebesgue measure zero.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), whose frontier is empty.

No source prints this result; it is a project lemma.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds for every `T : Mesh d` and `i : Fin T.card`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.volume_frontier_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.volume_frontier_cell {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) (i : Fin T.card) :
  MeasureTheory.volume (frontier (T.cell i)) = 0
```

**Proof record:** [[Mesh-Cell-Frontier-Null.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
