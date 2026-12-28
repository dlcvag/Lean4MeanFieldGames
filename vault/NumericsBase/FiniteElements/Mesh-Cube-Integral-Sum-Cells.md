---
type: "theorem"
title: "Bochner Integral over the Unit Cube as Sum over Mesh Cells"
summary: "The Bochner integral of an integrable function over [0, 1]^d equals the sum of its Bochner integrals over the cells of a periodic simplicial mesh."
tags: ["analysis", "finite-elements", "meshes", "measure-theory", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.setIntegral_Icc_eq_sum_cell"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a real normed vector space, let $T$ be a [[Periodic-Simplicial-Mesh]] of the closed unit cube $[0, 1]^d$ (affine simplicial cells, conforming with their integer translates), and let $f : \mathbb{R}^d \to E$ be integrable on $[0, 1]^d$ with respect to Lebesgue measure. Then

$$\int_{[0, 1]^d} f(x) \, dx = \sum_{i} \int_{K_i} f(x) \, dx,$$

where $K_i$ is the $i$-th [[Mesh-Cell]] of $T$ and the integrals are Bochner integrals. The identity has its usual meaning when $E$ is complete, a Banach space; when $E$ is not complete, Mathlib defines every Bochner integral into $E$ to be $0$, and both sides are $0$.

## Why it matters

Element-by-element assembly of global integrals is the core operation in finite-element variational formulations, stiffness matrices, and error estimates.

## Proof idea

Since `volume.restrict (Set.Icc 0 1)` equals the finite sum of `volume.restrict (T.cell i)` and `f` is integrable on each `T.cell i ⊆ Set.Icc 0 1`, `integral_finsetSum_measure` gives the identity immediately.

## Fidelity

**Setting, narrower than the source's.** The statement is proved only for the project's [[Periodic-Simplicial-Mesh]]: finitely many affine simplices, each with $d + 1$ affinely independent vertices, whose union is exactly the closed unit cube $[0, 1]^d$, whose interiors are pairwise disjoint, and which are conforming face to face with every integer translate of every cell. Ern and Guermond (2021) (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`) define a mesh of an arbitrary Lipschitz domain $D \subset \mathbb{R}^d$ with $d \ge 1$ (Definition 8.4, pp. 91–92; Definition 7.1, p. 75), whose cells come from a reference polyhedron that need not be a simplex, by geometric maps that need not be affine (Definition 8.6, p. 92), and they call it matching under Definition 8.11 (p. 94). The project's class is narrower in three ways: the domain is the unit cube, the cells are affine simplices, and conformity is also required with the integer translates of the cells, which a matching mesh of the cube need not satisfy (a triangulation of the unit square with two edges on its left side and one on its right is matching but not periodic). This note says nothing about meshes outside this class.

The case $d = 0$, which Definition 7.1 of the source excludes, is included: $\mathbb{R}^0$ is a single point and a mesh has exactly one cell, the whole space (`Mesh.card_eq_one_of_zero`), equal to the cube, and the identity is trivial.

No source prints this result; it is a project lemma. The source states no such assembly identity. **The target space need not be complete.** The Lean statement assumes only that $E$ is a real normed space, with no `CompleteSpace E`. Mathlib defines every Bochner integral into an incomplete space to be $0$ (`integral_of_not_completeSpace`), so for such an $E$ both sides are $0$ and the identity says nothing, even though `IntegrableOn f` holds; the hypothesis `hf` does not prevent this. For example, with $E$ the finitely supported real sequences under the $\ell^1$ norm and $f$ the constant first unit vector, the ordinary integral is that vector, while Mathlib's is $0$. The identity has its ordinary meaning exactly when $E$ is a Banach space, the case finite element work needs; the Statement says so.

The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, with `Mesh` and its companions taken from `NumericsBase.Spec.FiniteElements.Mesh`. Vacuity check: `hf : IntegrableOn f (Set.Icc 0 1) volume` makes $f$ integrable on every cell `T.cell i ⊆ Set.Icc 0 1`, so for a Banach space $E$ no integral in the identity defaults to $0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.setIntegral_Icc_eq_sum_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.setIntegral_Icc_eq_sum_cell.{u_1} {d : ℕ} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (T : NumericsBase.FiniteElements.Mesh d)
  {f : (Fin d → ℝ) → E} (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 1) MeasureTheory.volume) :
  ∫ (x : Fin d → ℝ) in Set.Icc 0 1, f x = ∑ i, ∫ (x : Fin d → ℝ) in T.cell i, f x
```

**Proof record:** [[Mesh-Cube-Integral-Sum-Cells.proof]]

## Lean dependencies

- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
