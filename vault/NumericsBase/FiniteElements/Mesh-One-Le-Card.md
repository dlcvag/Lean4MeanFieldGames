---
type: "theorem"
title: "Periodic Simplicial Mesh Has at Least One Cell"
summary: "Every periodic simplicial mesh of [0, 1]^d in any dimension d >= 0 has at least one cell."
tags: ["analysis", "finite-elements", "meshes", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.Mesh.one_le_card"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity"]
---

## Statement

For every $d \in \mathbb{N}$ and every [[Periodic-Simplicial-Mesh]] $T$ in dimension $d$, the number of cells satisfies

$$1 \le T.\operatorname{card}.$$

## Why it matters

Guarantees that `Fin T.card` is nonempty, so suprema over cells (such as `Mesh.size`) are genuine maxima rather than default zeros over an empty index set.

## Proof idea

The origin $0 \in [0, 1]^d$ lies in the union of the cells by `T.cover`, yielding a cell index `i : Fin T.card`, whence `1 ≤ T.card`.

## Fidelity

Standard sanity property of simplicial meshes covering $[0, 1]^d$. Blocked from the challenge because `Mesh` currently lives outside `Spec/` and `Interface/`. Vacuity check: holds for every `T : Mesh d` in every dimension $d \ge 0$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.Mesh.one_le_card`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.Mesh.one_le_card {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d) :
  1 ≤ T.card
```

**Proof record:** [[Mesh-One-Le-Card.proof]]

## Lean dependencies

- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
