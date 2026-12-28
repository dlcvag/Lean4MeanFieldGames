---
type: "theorem"
title: "Cell Diameter Bounded by Global Mesh Size"
summary: "Every cell diameter of a periodic simplicial mesh is bounded above by the global mesh size."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.diam_le_size"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and every cell index $i$, the [[Mesh-Cell-Diameter]] is at most the global [[Mesh-Size]]:

$$h_{K_i} \le h.$$

## Why it matters

Allows local cellwise error bounds in terms of $h_{K_i}$ to be aggregated into global bounds in terms of $h$.

## Proof idea

Direct application of `le_ciSup` to the finite range of `T.diam`.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), so every cell diameter and the mesh size are $0$.

No source prints this result; it is a project lemma. It is immediate from the source's definition of the meshsize $h := \max_{K} h_K$ (p. 92), but the source prints no statement of it. The project defines $h_K$ as the largest distance between two vertices of $K_i$, which equals the source's $\operatorname{diam}(K)$ for a simplex, since the vertices lie in the cell and [[Mesh-Cell-Distance-Le-Diam]] gives the other inequality. This note is not Lemma 11.1 of the source, which bounds the Jacobian of the geometric map.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds for every `T : Mesh d` and `i : Fin T.card`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.diam_le_size`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.diam_le_size {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d)
  (i : Fin T.card) : T.diam i ≤ T.size
```

**Proof record:** [[Mesh-Cell-Diam-Le-Size.proof]]

## Lean dependencies

- [[Mesh-Cell-Diameter]]
- [[Mesh-Size]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
