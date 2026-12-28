---
type: "definition"
title: "The half-open unit cube and periodic functions"
summary: "Coordinate space with the sup norm, the cube [0,1)^d standing for the torus, and periodicity."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Point", "TimeDependentMFGChallenge.Field", "TimeDependentMFGChallenge.Periodic.UnitCube", "TimeDependentMFGChallenge.Periodic.cubeMeasure", "TimeDependentMFGChallenge.Periodic.IsPeriodic"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

For $d \in \mathbb{N}$, a **point** is an element $x = (x_1,\dots,x_d)$ of $\mathbb{R}^d$, which carries the sup norm $\Vert x\Vert_\infty = \max_i |x_i|$. A **field** is a function $\mathbb{R}^d \to \mathbb{R}$.

The **unit cube** is $[0,1)^d \subseteq \mathbb{R}^d$, and the **cube measure** is Lebesgue measure restricted to it. It stands for the torus $\mathbb{T}^d$ in every integral over the state space.

A function $f$ from $\mathbb{R}^d$ to any type is **periodic** if $f(x + k) = f(x)$ for every $x \in \mathbb{R}^d$ and every $k \in \mathbb{Z}^d$.

## Why it matters

It fixes the types, the norm and the model of the torus used by every other definition of this chapter.

## Fidelity

The paper works on the flat torus $\mathbb{T}^d$ (`main.tex`, l. 202, 205). The half-open cube is a fundamental domain, so integrals over it agree with integrals over the torus for periodic functions. The Lean abbreviations add no meaning: `Point d` is `Fin d → ℝ`, `Field d` is `Point d → ℝ`, `cubeMeasure d` is `volume.restrict (UnitCube d)`.

- **Sup norm.** Mathlib's norm on `Fin d → ℝ` is the sup norm; the paper's $|p|$ is Euclidean. The norms are equivalent. Where a growth bound uses the norm, the class of Hamiltonians is the same up to enlarging the constant $C$ (see [[GU-Power-Growth-Assumption]]). This is argued in `docs/drafts/GomesUcer2026/DESIGN.md`, not proved in Lean.
- **Bare functions.** Functions on the cube are not required to be periodic unless stated; only their values on the cube matter. Periodicity is required of the data in [[GU-Problem-Setting]] and of test functions ([[GU-Test-Function]]).
- **Totalized integral.** Mathlib's integral of a function that is not integrable is $0$. Definitions here that integrate either require integrability or are used where it holds.

The definitions are those of the stationary challenge, restated.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Point`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Point (d : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
