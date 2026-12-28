---
type: "theorem"
title: "Finite Volume of Mesh Cells"
summary: "Every simplicial cell of a periodic simplicial mesh has finite d-dimensional Lebesgue measure."
tags: ["analysis", "finite-elements", "meshes", "measure-theory", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.volume_cell_lt_top"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and every cell index $i$, the $d$-dimensional Lebesgue measure of the [[Mesh-Cell]] $K_i$ is finite:

$$\operatorname{vol}(K_i) < \infty.$$

## Why it matters

Finite cell measure ensures that constant functions are integrable on each cell and that restricted Lebesgue measures on cells are finite measures.

## Proof idea

Every cell is compact (`Mesh.isCompact_cell`), and compact subsets of $\mathbb{R}^d$ have finite Lebesgue measure (`IsCompact.measure_lt_top`).

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), of measure $1$.

No source prints this result; it is a project lemma. The conclusion is a strict inequality with $\infty$ in $[0, \infty]$, not a real number that could stand for $\infty$.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds for every `T : Mesh d` and `i : Fin T.card`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.volume_cell_lt_top`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.volume_cell_lt_top {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d)
  (i : Fin T.card) : MeasureTheory.volume (T.cell i) < ⊤
```

**Proof record:** [[Mesh-Cell-Volume-Finite.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
