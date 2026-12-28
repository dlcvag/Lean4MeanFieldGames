---
type: "definition"
title: "Simplex Hull"
summary: "The convex hull in R^d of the range of d + 1 vertices; it is the closed d-simplex when the vertices are affinely independent."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: []
lean: ["NumericsBase.FiniteElements.simplexHull"]
sources: []
authored_by: ["antigravity"]
---

## Statement

For $d \in \mathbb{N}$ and a family of $d + 1$ vertices $v : \{0, \dots, d\} \to \mathbb{R}^d$, the simplex hull of $v$ is the convex hull of the set of vertices:

$$\operatorname{simplexHull}(v) = \operatorname{conv}\{v_0, \dots, v_d\} \subseteq \mathbb{R}^d.$$

## Why it matters

Closed simplices, which are these hulls for affinely independent vertices, are the building blocks of simplicial finite-element triangulations in arbitrary dimension $d$.

## Proof idea

Defined as the abbreviation `convexHull ℝ (Set.range v)`.

## Fidelity

This is the convex hull of any $d + 1$ points, with no independence hypothesis. It is a closed $d$-simplex in the sense of Ern and Guermond (2021), Chapter 7, Definition 7.1, printed p. 75 (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`), which takes $d \ge 1$ and requires $v_1 - v_0, \dots, v_d - v_0$ to be linearly independent (that is, $v$ affinely independent), only when $v$ is affinely independent. For a dependent family the hull is degenerate: for $d = 1$ and $v_0 = v_1 = 0$ it is the point $\{0\}$, not an interval. Affine independence is not bundled into `simplexHull`; it is a hypothesis of the theorems that need it (for example [[Simplex-Extreme-Points]]) or is carried by the mesh structure.

Vacuity check: defined for every $v$; the hull is nonempty for $d + 1 \ge 1$ vertices.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.simplexHull`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.simplexHull {d : ℕ} (v : Fin (d + 1) → Fin d → ℝ) : Set (Fin d → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
