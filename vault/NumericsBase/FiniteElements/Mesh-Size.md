---
type: "definition"
title: "Mesh Size"
summary: "The global mesh size h of a periodic simplicial mesh, defined as the supremum of its cell diameters."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: ["Global Mesh Size"]
lean: ["NumericsBase.FiniteElements.Mesh.size"]
sources: []
authored_by: ["antigravity"]
---

## Statement

Given a [[Periodic-Simplicial-Mesh]] $T$ in dimension $d$, the global mesh size $h$ of $T$ is the supremum of the [[Mesh-Cell-Diameter]] values over all cells $i$ of $T$:

$$h = \sup_{i} h_{K_i}.$$

## Why it matters

The global mesh size $h$ is the discretization parameter in convergence rates for finite-element approximations of PDEs and mean field games.

## Proof idea

Defined via `⨆ i, T.diam i`.

## Fidelity

Matches Ern and Guermond (2021), Chapter 11 (`ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`). Vacuity check: `Mesh.one_le_card` proves `1 ≤ T.card`, so `Fin T.card` is always finite and nonempty and `⨆` is a genuine maximum.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.Mesh.size`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.Mesh.size {d : ℕ} (T : NumericsBase.FiniteElements.Mesh d) : ℝ
```

## Lean dependencies

- [[Periodic-Simplicial-Mesh]]
<!-- generated:end -->
