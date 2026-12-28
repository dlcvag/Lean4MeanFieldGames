---
type: "definition"
title: "Absolutely continuous and singular parts of the time derivative"
summary: "The density of the absolutely continuous part of u_t, and the condition that its singular part is nonnegative."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Cylinder.timeDerivAC", "TimeDependentMFGChallenge.Cylinder.SingularPartNonneg"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $\nu$ be a finite signed measure on [[GU-Cylinder|space-time]], over the [[GU-Unit-Cube|coordinate space]] $\mathbb{R}^d$ (the time derivative $u_t$ of a [[GU-BV-Function|bounded-variation datum]]). By the Lebesgue decomposition with respect to Lebesgue measure $dz$ on $\mathbb{R}\times\mathbb{R}^d$ (Mathlib's, through the Jordan decomposition),
$$
\nu = u_t^{\rm ac}\,dz + \nu^{\rm s}, \qquad \nu^{\rm s} \perp dz .
$$
- The density $u_t^{\rm ac}$ is a function on space-time, defined up to null sets.
- The singular part is **nonnegative** if $\nu^{\rm s}(A) \ge 0$ for every measurable set $A$; that is, $u_t^{\rm s} \ge 0$.

## Why it matters

The Hamilton–Jacobi condition of [[GU-MFG-Solution]], the integrability bounds of [[GU-Solution-Regularity]] and [[GU-HJ-Upper-Integrability]], and the subsolution class [[GU-Subsolution-Class]] are all stated through these two notions.

## Fidelity

The paper (`main.tex`, l. 517–523) writes $du_t = u_t^{\rm ac}\,dxdt + du_t^{\rm s}$ with $u_t^{\rm ac}\in L^1(Q)$, and $u_t^{\rm s}\ge 0$ for nonnegativity of the singular measure. The Lean uses Mathlib's `SignedMeasure.rnDeriv` and `SignedMeasure.singularPart` with respect to `volume` on $\mathbb{R}\times\mathbb{R}^d$ (not restricted to $Q$); since $\nu$ vanishes off $Q$ these agree with the restricted version on $Q$.

- **Function, not class.** `timeDerivAC ν` is one chosen function; statements about it are made almost everywhere.
- **Not stated: $u_t^{\rm ac} \in L^1$.** It follows from $\nu$ being finite, and the Lean definition does not need it.
- **Mathlib's decomposition.** The density is the difference of the two real-valued densities of the Jordan parts of $\nu$; the singular part is the difference of their singular parts. I did not check against the Mathlib sources that this is the Lebesgue decomposition of $\nu$ for every finite $\nu$; the design note records that the names are confirmed.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Cylinder.timeDerivAC`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Cylinder.timeDerivAC {d : ℕ}
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d)) :
  TimeDependentMFGChallenge.STField d
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
