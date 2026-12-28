---
type: "theorem"
title: "Intersection of Distinct Mesh Cells Lies in Their Frontiers"
summary: "Any two distinct cells of a periodic simplicial mesh intersect precisely in the intersection of their frontiers."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_frontier_inter"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and any two distinct cell indices $i \ne j$, the [[Mesh-Cell]] sets $K_i$ and $K_j$ satisfy

$$K_i \cap K_j = \partial K_i \cap \partial K_j.$$

## Why it matters

This shows that distinct mesh cells can only meet along their boundaries, bridging interior disjointness to the frontier-conformity axiom.

## Proof idea

Because $K_i$ and $K_j$ are closed, $\partial K_i \subseteq K_i$ and $\partial K_j \subseteq K_j$. Conversely, if $x \in K_i \cap K_j$, then $x$ cannot lie in $\operatorname{int}(K_i)$ (as $\operatorname{int}(K_i)$ is an open neighborhood of $x$ meeting $K_j = \overline{\operatorname{int}(K_j)}$, which would force $\operatorname{int}(K_i) \cap \operatorname{int}(K_j) \ne \emptyset$, contradicting `Mesh.interior_disjoint`), and symmetrically $x \notin \operatorname{int}(K_j)$.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), so there are no two distinct cells and the statement holds vacuously in that dimension.

No source prints this result; it is a project lemma. The source states no such result; the proof uses only that the cells are closed, convex, have nonempty interiors and have disjoint interiors.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: for $d \ge 1$ a mesh with two cells exists (for $d = 1$, the intervals $[0, 1/2]$ and $[1/2, 1]$), so the hypothesis $i \ne j$ is satisfiable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_frontier_inter`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_frontier_inter {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) {i j : Fin T.card} (hij : i ≠ j) :
  T.cell i ∩ T.cell j = frontier (T.cell i) ∩ frontier (T.cell j)
```

**Proof record:** [[Mesh-Distinct-Cells-Frontier-Intersection.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
