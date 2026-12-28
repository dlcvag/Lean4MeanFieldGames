---
type: "theorem"
title: "Positivity of Global Mesh Size in Positive Dimension"
summary: "In dimension d >= 1, every periodic simplicial mesh of [0, 1]^d has strictly positive global mesh size."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.size_pos"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$ with $1 \le d$ and every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), the global [[Mesh-Size]] is strictly positive:

$$0 < h.$$

## Why it matters

Strict positivity of $h$ allows dividing by $h$ in inverse inequalities and confirms that nondegenerate triangulations of $[0, 1]^d$ ($d \ge 1$) cannot have zero diameter.

## Proof idea

Pick a cell index $i$ (using `Mesh.one_le_card`). Since $d \ge 1$, the cell has at least two distinct indices $0, 1 \in \mathrm{Fin}\; (d + 1)$, and affine independence forces $v_i(0) \ne v_i(1)$, giving $0 < \lvert v_i(0) - v_i(1) \rvert \le h_{K_i} \le h$.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

No source prints this result; it is a project lemma. The case $d = 0$ is left out because the statement is false there: $\mathbb{R}^0$ is one point and `Mesh.size_eq_zero_of_zero` shows $h = 0$ (the source's Definition 7.1 excludes $d = 0$ anyway).

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds for every `T : Mesh d` with `1 ≤ d`, and `Mesh d` is inhabited for every $d$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.size_pos`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.size_pos {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d)
  (hd : 1 ≤ d) : 0 < T.size
```

**Proof record:** [[Mesh-Size-Pos.proof]]

## Lean dependencies

- [[Mesh-Size]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
