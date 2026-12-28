---
type: "theorem"
title: "Extreme Points of a Nondegenerate Simplex"
summary: "The extreme points of the closed simplex spanned by d + 1 affinely independent vertices in R^d are precisely those vertices."
tags: ["analysis", "finite-elements", "meshes", "convex", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.extremePoints_simplexHull"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity"]
---

## Statement

For every $d \in \mathbb{N}$ and every affinely independent family of $d + 1$ vertices $v : \{0, \dots, d\} \to \mathbb{R}^d$, the set of extreme points of the [[Simplex-Hull]] $\operatorname{simplexHull}(v)$ equals the set of vertices $\{v_0, \dots, v_d\}$.

## Why it matters

Identifying extreme points with vertices is the geometric key to deducing that any face shared by two simplices is spanned by their common vertices.

## Proof idea

Extreme points of a convex hull are always contained in the generating set. Conversely, affine independence makes barycentric coordinates unique; if a vertex $v_a$ lies in an open segment between two points of $\operatorname{simplexHull}(v)$, nonnegativity of the barycentric coordinates forces all coordinates other than $a$ to vanish for both endpoints, so both equal $v_a$.

## Fidelity

Project lemma: no source prints this statement. It is a standard consequence of the definition of a simplex and its barycentric coordinates (Ern and Guermond (2021), Chapter 7, Definition 7.1, `ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`, which defines simplices but does not state the extreme-point identity), and the proof idea above is the project's own. It is used for simplicial conformity. It has no challenge. Vacuity check: holds for any affinely independent family of $d + 1$ points in $\mathbb{R}^d$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.extremePoints_simplexHull`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.extremePoints_simplexHull {d : ℕ} {v : Fin (d + 1) → Fin d → ℝ}
  (hv : AffineIndependent ℝ v) :
  Set.extremePoints ℝ (NumericsBase.FiniteElements.simplexHull v) = Set.range v
```

**Proof record:** [[Simplex-Extreme-Points.proof]]

## Lean dependencies

- [[Simplex-Hull]]
<!-- generated:end -->
