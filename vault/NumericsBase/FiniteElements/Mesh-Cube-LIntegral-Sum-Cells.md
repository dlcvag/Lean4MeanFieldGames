---
type: "theorem"
title: "Lower Lebesgue Integral over the Unit Cube as Sum over Mesh Cells"
summary: "The lower Lebesgue integral of any extended nonnegative function over [0, 1]^d equals the sum of its lower Lebesgue integrals over the cells of a periodic simplicial mesh."
tags: ["analysis", "finite-elements", "meshes", "measure-theory", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.setLIntegral_Icc_eq_sum_cell"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and every function $f : \mathbb{R}^d \to [0, \infty]$,

$$\int_{[0, 1]^d}^{-} f(x) \, dx = \sum_{i} \int_{K_i}^{-} f(x) \, dx,$$

where $K_i$ is the $i$-th [[Mesh-Cell]] of $T$.

## Why it matters

Splitting lower Lebesgue integrals elementwise lets $L^p$ norms (`eLpNorm`) on the torus or unit cube be assembled from local element contributions without extra measurability assumptions.

## Proof idea

Because cell frontiers have measure zero and cell interiors are pairwise disjoint and cover $[0, 1]^d$ up to a null set, the restricted Lebesgue measure on $[0, 1]^d$ equals the finite sum of the restricted Lebesgue measures on the cells $K_i$; integrating $f$ against this measure identity yields the result.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), equal to the cube, and the identity is trivial.

No source prints this result; it is a project lemma. The source states no such assembly identity. The integral is Mathlib's lower Lebesgue integral `lintegral`, defined for every $f : \mathbb{R}^d \to [0, \infty]$ with no measurability assumption, and additive in the measure, so no junk value enters.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: holds unconditionally for every `f : (Fin d → ℝ) → ℝ≥0∞`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.setLIntegral_Icc_eq_sum_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.setLIntegral_Icc_eq_sum_cell {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) (f : (Fin d → ℝ) → ENNReal) :
  ∫⁻ (x : Fin d → ℝ) in Set.Icc 0 1, f x = ∑ i, ∫⁻ (x : Fin d → ℝ) in T.cell i, f x
```

**Proof record:** [[Mesh-Cube-LIntegral-Sum-Cells.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
