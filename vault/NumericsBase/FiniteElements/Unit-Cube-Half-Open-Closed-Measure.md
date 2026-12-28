---
type: "theorem"
title: "Equality of Restricted Lebesgue Measures on Half-Open and Closed Unit Cubes"
summary: "Lebesgue measure restricted to the half-open unit cube [0, 1)^d equals Lebesgue measure restricted to the closed unit cube [0, 1]^d."
tags: ["analysis", "finite-elements", "meshes", "measure-theory", "project-lemma"]
aliases: []
lean: ["NumericsBase.FiniteElements.volume_restrict_unitCube_Ico_eq_Icc"]
challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"
sources: []
authored_by: ["antigravity"]
---

## Statement

For every $d \in \mathbb{N}$, Lebesgue measure on $\mathbb{R}^d$ restricted to the half-open unit cube $[0, 1)^d$ equals Lebesgue measure restricted to the closed unit cube $[0, 1]^d$.

## Why it matters

Periodic functions and torus integrals are often formulated on the fundamental domain $[0, 1)^d$, whereas closed simplicial meshes cover $[0, 1]^d$; this measure equality lets integrals, integrability, $L^p$ membership, and almost-everywhere statements transfer directly between the two domains.

## Proof idea

In each coordinate, $[0, 1)$ and $[0, 1]$ differ by the singleton $\{1\}$, which has Lebesgue measure zero (`Ico_ae_eq_Icc`). Taking the $d$-fold product via `Measure.ae_eq_set_pi` shows $[0, 1)^d =^{\mathrm{a.e.}} [0, 1]^d$, so their restricted Lebesgue measures coincide.

## Fidelity

Elementary measure-theoretic bridge connecting periodic torus domains $[0, 1)^d$ to closed simplicial mesh covers $[0, 1]^d$. Uses Mathlib definitions only and is included in `Challenges.NumericsBase.FiniteElements.MeshGeometry`. Vacuity check: holds for every $d \in \mathbb{N}$, with no partial operations.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.FiniteElements.MeshGeometry`

**Lean:** `NumericsBase.FiniteElements.volume_restrict_unitCube_Ico_eq_Icc`, in `NumericsBase.FiniteElements.MeshGeometry`

```lean
NumericsBase.FiniteElements.volume_restrict_unitCube_Ico_eq_Icc (d : ℕ) :
  MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1) =
    MeasureTheory.volume.restrict (Set.Icc 0 1)
```

**Proof record:** [[Unit-Cube-Half-Open-Closed-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
