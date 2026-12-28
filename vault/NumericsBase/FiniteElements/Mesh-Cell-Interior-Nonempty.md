---
type: "theorem"
title: "Nonempty Interior of Mesh Cells"
summary: "Every simplicial cell of a periodic simplicial mesh has nonempty topological interior in R^d."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.interior_cell_nonempty"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and every cell index $i$, the topological interior $\operatorname{int}(K_i)$ of the [[Mesh-Cell]] $K_i$ is nonempty.

## Why it matters

Nonempty cell interiors guarantee that nondegenerate simplices carry positive measure and that cellwise derivatives and uniqueness of polynomial coefficients are well-posed.

## Proof idea

Because the $d + 1$ vertices of $K_i$ are affinely independent in $\mathbb{R}^d$, the affine map from the standard $d$-simplex to $K_i$ is a homeomorphism; the barycenter has strictly positive barycentric coordinates and lies in the open interior of $K_i$.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), which is open and nonempty.

No source prints this result; it is a project lemma. The source assumes nonempty cell interiors as part of Definition 8.4 rather than proving it; here it is derived from the affine independence of the vertices.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds for every `T : Mesh d` and `i : Fin T.card`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.interior_cell_nonempty`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.interior_cell_nonempty {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) (i : Fin T.card) : (interior (T.cell i)).Nonempty
```

**Proof record:** [[Mesh-Cell-Interior-Nonempty.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
