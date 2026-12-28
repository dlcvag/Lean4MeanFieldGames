---
type: "theorem"
title: "Zero-Dimensional Mesh Has Exactly One Cell"
summary: "Every periodic simplicial mesh in dimension d = 0 has exactly one cell."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.card_eq_one_of_zero"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity"]
---

## Statement

Every [[Periodic-Simplicial-Mesh]] $T$ in dimension $d = 0$ has cell count

$$T.\operatorname{card} = 1.$$

## Why it matters

Characterizes the degenerate base case $d = 0$ cleanly, confirming that the mesh axioms are consistent and uniquely determine the triangulation of the singleton cube $[0, 1]^0$.

## Proof idea

By `Mesh.one_le_card`, $1 \le T.\operatorname{card}$. On the other hand, in $\mathbb{R}^0$ every cell interior is the entire singleton space, so `Mesh.interior_disjoint` forbids two distinct cell indices, forcing $T.\operatorname{card} = 1$.

## Fidelity

Edge-case characterization for $d = 0$ in the formalization. Blocked from the challenge because `Mesh` currently lives outside `Spec/` and `Interface/`. Vacuity check: `Mesh 0` is inhabited (by the unique $0$-simplex at the unique point of `Fin 0 → ℝ`).

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.card_eq_one_of_zero`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.card_eq_one_of_zero (T : NumericsBase.FiniteElements.Mesh 0) :
  T.card = 1
```

**Proof record:** [[Mesh-Zero-Dim-Card.proof]]

## Lean dependencies

- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
