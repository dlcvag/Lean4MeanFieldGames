---
type: "theorem"
title: "Almost-Everywhere Unique Cell Interior Membership"
summary: "Almost every point of the closed unit cube [0, 1]^d lies in the interior of a unique cell of a periodic simplicial mesh."
tags: ["analysis", "finite-elements", "meshes", "measure-theory", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.ae_existsUnique_mem_interior_cell"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$ and every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), for almost every $x \in [0, 1]^d$ with respect to Lebesgue measure restricted to $[0, 1]^d$, there exists a unique cell index $i$ such that $x \in \operatorname{int}(K_i)$, where $K_i$ is the [[Mesh-Cell]] of index $i$.

## Why it matters

This ensures that piecewise-defined finite-element functions and gradients are unambiguously defined almost everywhere on $[0, 1]^d$.

## Proof idea

The closed cells cover $[0, 1]^d$, and each cell is the union of its interior and its frontier. The finite union of cell frontiers has measure zero (`Mesh.volume_frontier_cell`), so almost every point of $[0, 1]^d$ lies in at least one cell interior, and `Mesh.interior_disjoint` makes that cell index unique.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), so the cube has measure $1$ and its one point lies in the interior of that one cell.

No source prints this result; it is a project lemma. The source has no such statement; it follows from the mesh axioms and [[Mesh-Cell-Frontier-Null]].

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: $[0, 1]^d$ has Lebesgue measure $1$, so the almost-everywhere statement is not vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.ae_existsUnique_mem_interior_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.ae_existsUnique_mem_interior_cell {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) :
  ∀ᵐ (x : Fin d → ℝ) ∂MeasureTheory.volume.restrict (Set.Icc 0 1), ∃! i, x ∈ interior (T.cell i)
```

**Proof record:** [[Mesh-AE-Unique-Cell-Interior.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
