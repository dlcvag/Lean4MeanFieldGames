---
type: "theorem"
title: "Zero-Dimensional Mesh Has Mesh Size Zero"
summary: "Every periodic simplicial mesh in dimension d = 0 has global mesh size zero."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.size_eq_zero_of_zero"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity"]
---

## Statement

Every [[Periodic-Simplicial-Mesh]] $T$ in dimension $d = 0$ has global [[Mesh-Size]] equal to zero:

$$h = 0.$$

## Why it matters

Shows that the hypothesis $1 \le d$ in `Mesh.size_pos` is sharp: in dimension $0$, the only point in $\mathbb{R}^0$ has distance $0$ from itself, so every cell diameter and the global mesh size vanish.

## Proof idea

In `Fin 0 → ℝ`, every vector is $0$, so `euclideanNorm` is identically $0$, every cell diameter is $0$, and their supremum is $0$.

## Fidelity

Edge-case characterization for $d = 0$ in the formalization. Blocked from the challenge because `Mesh` and `Mesh.size` currently live outside `Spec/` and `Interface/`. Vacuity check: `Mesh 0` is inhabited.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.size_eq_zero_of_zero`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.size_eq_zero_of_zero (T : NumericsBase.FiniteElements.Mesh 0) :
  T.size = 0
```

**Proof record:** [[Mesh-Zero-Dim-Size.proof]]

## Lean dependencies

- [[Mesh-Size]]
- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
