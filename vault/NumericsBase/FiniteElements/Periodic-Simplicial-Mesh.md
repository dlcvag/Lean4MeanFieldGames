---
type: "definition"
title: "Periodic Simplicial Mesh"
summary: "A conforming periodic simplicial mesh of the closed unit cube [0, 1]^d with nondegenerate cells, pairwise disjoint interiors, and periodic face-to-face conformity."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: ["Simplicial Mesh of the Unit Cube"]
lean: ["NumericsBase.FiniteElements.Mesh", "NumericsBase.FiniteElements.Mesh.mk", "NumericsBase.FiniteElements.Mesh.card", "NumericsBase.FiniteElements.Mesh.vertex"]
sources: []
authored_by: ["antigravity"]
---

## Statement

For $d \in \mathbb{N}$, a periodic simplicial mesh $T$ of the closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ consists of:
- a natural number $\operatorname{card} \in \mathbb{N}$ giving the number of simplicial cells;
- for each cell index $i \in \{0, \dots, \operatorname{card} - 1\}$, a family of $d + 1$ vertices $v_i : \{0, \dots, d\} \to \mathbb{R}^d$ that are affinely independent over $\mathbb{R}$;
- a covering condition: the union of the [[Simplex-Hull]] sets $\operatorname{simplexHull}(v_i)$ over all cell indices $i$ equals $[0, 1]^d$;
- interior disjointness: for any $i \ne j$, the topological interiors of $\operatorname{simplexHull}(v_i)$ and $\operatorname{simplexHull}(v_j)$ are disjoint;
- periodic face-to-face conformity: for any cell indices $i, j$ and any $k \in \mathbb{Z}^d$ with $i \ne j$ or $k \ne 0$, there exists a subset $S \subseteq \{0, \dots, d\}$ such that the intersection of the frontier of $\operatorname{simplexHull}(v_i)$ with the frontier of the [[Integer-Lattice-Shift]] image $\operatorname{shift}_k(\operatorname{simplexHull}(v_j))$ equals the convex hull of $\{v_i(a) \mid a \in S\}$.

## Why it matters

This is the core geometric data structure for conforming periodic $P_1$ finite-element spaces on the $d$-dimensional flat torus $\mathbb{T}^d \cong [0, 1]^d / \mathbb{Z}^d$.

## Proof idea

Bundled as a Lean structure `Mesh (d : ℕ)` carrying `card`, `vertex`, `affineIndependent`, `cover`, `interior_disjoint`, and `conforming`.

## Fidelity

Adapts the conforming simplicial mesh definition of Ern and Guermond (2021), Chapters 7–8 (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`), to the periodic unit cube $[0, 1]^d$. Vacuity check: inhabited in every dimension $d \ge 0$ (e.g., for $d = 0$ a single $0$-simplex, for $d = 1$ the interval $[0, 1]$, and for general $d$ the Kuhn triangulation of $[0, 1]^d$).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.Mesh`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.Mesh (d : ℕ) : Type
```

## Lean dependencies

- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
<!-- generated:end -->
