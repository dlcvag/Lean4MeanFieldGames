---
type: "theorem"
title: "Intersection of Translated Mesh Cells Lies in Their Frontiers"
summary: "Whenever i != j or k != 0, a cell K_i and the integer lattice translate K_j + k of a cell meet precisely in the intersection of their frontiers."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_frontier_inter"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), any cell indices $i, j$, and any lattice vector $k \in \mathbb{Z}^d$ such that $i \ne j$ or $k \ne 0$, the [[Mesh-Cell]] $K_i$ and the [[Integer-Lattice-Shift]] image $\operatorname{shift}_k(K_j)$ satisfy

$$K_i \cap \operatorname{shift}_k(K_j) = \partial K_i \cap \partial\bigl(\operatorname{shift}_k(K_j)\bigr).$$

## Why it matters

Extends the frontier-intersection property across periodic boundaries of $[0, 1]^d$, allowing periodic face matching between cells on opposite cube faces.

## Proof idea

When $k = 0$, this is `Mesh.cell_inter_cell_eq_frontier_inter`. When $k \ne 0$, the interior of $K_i$ lies inside $(0, 1)^d$ while the interior of $\operatorname{shift}_k(K_j)$ lies inside $\operatorname{shift}_k((0, 1)^d)$, which is disjoint from $(0, 1)^d$. Since each closed simplex is the closure of its interior, no point of $K_i \cap \operatorname{shift}_k(K_j)$ can lie in either interior.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), and the only lattice vector is $k = 0$, so the hypothesis $i \ne j \lor k \ne 0$ cannot hold and the statement is vacuous in that dimension.

No source prints this result; it is a project lemma. The source states no such result: its meshes are not periodic. The statement depends on the cells lying in the unit cube, since the proof uses that cell interiors lie in $(0, 1)^d$, which is disjoint from its translates by nonzero integer vectors; it does not use the conformity field. For a mesh of a larger domain it fails: the one-cell mesh $[0, 2]$ of $(0, 2)$ meets its translate by $1$ in $[1, 2]$, while their frontiers do not meet.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: for $d = 1$ the one-cell mesh $[0, 1]$ with $k = 1$ satisfies the hypothesis, and the two sides are both $\{1\}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_frontier_inter`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_frontier_inter {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) {i j : Fin T.card} {k : Fin d → ℤ} (h : i ≠ j ∨ k ≠ 0) :
  T.cell i ∩ NumericsBase.FiniteElements.shift k '' T.cell j =
    frontier (T.cell i) ∩ frontier (NumericsBase.FiniteElements.shift k '' T.cell j)
```

**Proof record:** [[Mesh-Translated-Cells-Frontier-Intersection.proof]]

## Lean dependencies

- [[Integer-Lattice-Shift]]
- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
