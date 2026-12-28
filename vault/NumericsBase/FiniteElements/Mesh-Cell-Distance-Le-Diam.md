---
type: "theorem"
title: "Euclidean Distance in a Mesh Cell Bounded by Cell Diameter"
summary: "Any two points in a simplicial cell K_i of a periodic simplicial mesh lie at Euclidean distance at most the cell diameter diam(i)."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.euclideanNorm_sub_le_diam"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), every cell index $i$, and any two points $x, y$ in the [[Mesh-Cell]] $K_i$, the [[Coordinate-Euclidean-Norm]] of $x - y$ is bounded above by the [[Mesh-Cell-Diameter]]:

$$\lvert x - y \rvert \le h_{K_i}.$$

## Why it matters

Confirms that the vertex-pair maximum definition of `Mesh.diam` controls the Euclidean distance between arbitrary points in the cell, as needed in local Taylor and Lipschitz estimates.

## Proof idea

Write $x$ and $y$ as convex combinations of the vertices of $K_i$. By convexity of the Euclidean norm and the triangle inequality, $\lvert x - y \rvert$ is bounded by a convex combination of vertex-to-vertex distances $\lvert v_i(a) - v_i(b) \rvert \le h_{K_i}$.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), so $x = y$ and both sides are $0$.

No source prints this result; it is a project lemma. The source defines $h_K := \max_{x_1, x_2 \in K} \lVert x_1 - x_2 \rVert_2$ (p. 92), so for it the inequality is the definition. The project defines $h_{K_i}$ instead as the largest Euclidean distance between two vertices of $K_i$, and this lemma shows that this vertex maximum bounds every distance in the cell, so that for a simplex the two definitions agree. It is not Lemma 11.1 of the source, which bounds the Jacobian of the geometric map.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds for every `T : Mesh d`, `i : Fin T.card`, and `x, y ∈ T.cell i`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.euclideanNorm_sub_le_diam`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.euclideanNorm_sub_le_diam {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) (i : Fin T.card) {x y : Fin d → ℝ} (hx : x ∈ T.cell i)
  (hy : y ∈ T.cell i) : NumericsBase.FiniteElements.euclideanNorm (x - y) ≤ T.diam i
```

**Proof record:** [[Mesh-Cell-Distance-Le-Diam.proof]]

## Lean dependencies

- [[Coordinate-Euclidean-Norm]]
- [[Mesh-Cell]]
- [[Mesh-Cell-Diameter]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
