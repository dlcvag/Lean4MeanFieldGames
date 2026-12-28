---
type: "theorem"
title: "Mesh Cell Intersection Equals Convex Hull of Shared Vertices"
summary: "For any two cells K_i and K_j of a periodic simplicial mesh, K_i cap K_j equals the convex hull of their shared vertices."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_convexHull"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and any cell indices $i, j$, the intersection of the [[Mesh-Cell]] sets $K_i$ and $K_j$ equals the convex hull of their shared vertices:

$$K_i \cap K_j = \operatorname{conv}\bigl(\{v_i(a) \mid a \in \{0, \dots, d\}\} \cap \{v_j(b) \mid b \in \{0, \dots, d\}\}\bigr).$$

## Why it matters

This is the standard interior face-conformity property of simplicial triangulations, ensuring that piecewise-affine functions determined by vertex values glue continuously across interior faces.

## Proof idea

Immediate specialization of `Mesh.cell_inter_shift_cell_eq_convexHull` to $k = 0$.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), so $i = j$ and the identity is the definition of the cell.

No source prints this result; it is a project lemma. The closest printed passage is the remark after Proposition 8.12 of the source (p. 94): for a matching mesh, two distinct cells that meet do so in a common face, edge or vertex. This note proves the corresponding identity only for the project's periodic meshes, where it follows from the conformity field with $k = 0$, and it also covers $i = j$ and the case $K_i \cap K_j = \emptyset$, where the hull of no shared vertices is empty.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds unconditionally for all $i, j$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_convexHull`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_convexHull {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) (i j : Fin T.card) :
  T.cell i ∩ T.cell j = (convexHull ℝ) (Set.range (T.vertex i) ∩ Set.range (T.vertex j))
```

**Proof record:** [[Mesh-Cell-Intersection-Convex-Hull.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
