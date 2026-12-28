---
type: "definition"
title: "Integer Lattice Shift"
summary: "Translation on coordinate space R^d by an integer lattice vector k in Z^d."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: ["Lattice Translation"]
lean: ["NumericsBase.FiniteElements.shift"]
sources: []
authored_by: ["antigravity"]
---

## Statement

For $d \in \mathbb{N}$, an integer lattice vector $k \in \mathbb{Z}^d$, and a point $x \in \mathbb{R}^d$, the integer lattice shift of $x$ by $k$ is the vector $x + k \in \mathbb{R}^d$ with coordinates $(x + k)_i = x_i + k_i$.

## Why it matters

Integer lattice translations express periodicity on the unit cube $[0, 1]^d$ and periodic face-to-face conformity across opposite boundaries of the cube.

## Proof idea

Direct pointwise definition `x + fun i => (k i : ℝ)`.

## Fidelity

Matches the periodic mesh shift operator in the MFG finite-element framework. Vacuity check: total translation on `Fin d → ℝ`, with no partial operations.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.shift`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.shift {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) : Fin d → ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
