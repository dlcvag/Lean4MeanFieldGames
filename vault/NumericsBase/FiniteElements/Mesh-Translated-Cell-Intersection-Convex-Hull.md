---
type: "theorem"
title: "Translated Mesh Cell Intersection Equals Convex Hull of Shared Vertices"
summary: "For any two cells K_i and K_j of a periodic simplicial mesh and any integer lattice shift k, K_i cap (K_j + k) equals the convex hull of their shared vertices."
tags: ["analysis", "finite-elements", "meshes"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_convexHull"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity"]
---

## Statement

For every $d \in \mathbb{N}$, every [[Periodic-Simplicial-Mesh]] $T$ in dimension $d$, any cell indices $i, j$, and any lattice vector $k \in \mathbb{Z}^d$, the intersection of the [[Mesh-Cell]] $K_i$ with the [[Integer-Lattice-Shift]] image $\operatorname{shift}_k(K_j)$ equals the convex hull of the vertices shared by $K_i$ and $\operatorname{shift}_k(K_j)$:

$$K_i \cap \operatorname{shift}_k(K_j) = \operatorname{conv}\Bigl(\{v_i(a) \mid a \in \{0, \dots, d\}\} \cap \operatorname{shift}_k\bigl(\{v_j(b) \mid b \in \{0, \dots, d\}\}\bigr)\Bigr).$$

## Why it matters

This is the fundamental face-matching theorem for periodic conforming meshes: piecewise-affine functions agreeing on shared periodic vertices automatically agree on every shared face, guaranteeing global continuity of periodic $P_1$ finite elements.

## Proof idea

When $i = j$ and $k = 0$, both sides equal $K_i$. Otherwise, by `Mesh.cell_inter_shift_cell_eq_frontier_inter` and `Mesh.conforming`, $K_i \cap \operatorname{shift}_k(K_j)$ is both a sub-simplex spanned by a subset of vertices of $K_i$ and (by symmetry with $-k$) a sub-simplex spanned by a subset of vertices of $\operatorname{shift}_k(K_j)$. Applying `extremePoints_simplexHull` to both representations shows those two vertex subsets coincide and equal the set of shared vertices.

## Fidelity

Periodic adaptation of Ern and Guermond (2021), Chapter 8 (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`). Blocked from the challenge because `Mesh`, `Mesh.cell`, and `shift` currently live outside `Spec/` and `Interface/`. Vacuity check: holds unconditionally for all $i, j, k$ (including $i = j, k = 0$ and disjoint intersections where both sides are empty).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_convexHull`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_convexHull {d : ℕ}
  (T : NumericsBase.FiniteElements.Mesh d) (i j : Fin T.card) (k : Fin d → ℤ) :
  T.cell i ∩ NumericsBase.FiniteElements.shift k '' T.cell j =
    (convexHull ℝ)
      (Set.range (T.vertex i) ∩ NumericsBase.FiniteElements.shift k '' Set.range (T.vertex j))
```

**Proof record:** [[Mesh-Translated-Cell-Intersection-Convex-Hull.proof]]

## Lean dependencies

- [[Integer-Lattice-Shift]]
- [[Mesh-Cell]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
