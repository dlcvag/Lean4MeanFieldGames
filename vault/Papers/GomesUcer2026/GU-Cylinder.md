---
type: "definition"
title: "The space-time cylinder"
summary: "Space-time points, the open cylinder (0,T) times the unit cube, its measure, and periodicity in space."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.SpaceTime", "TimeDependentMFGChallenge.STField", "TimeDependentMFGChallenge.STGradient", "TimeDependentMFGChallenge.Cylinder.IsPeriodicInSpace", "TimeDependentMFGChallenge.Cylinder.cylinder", "TimeDependentMFGChallenge.Cylinder.cylMeasure"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

A **space-time point** is a pair $z = (t,x) \in \mathbb{R} \times \mathbb{R}^d$, time first. A **space-time field** is a function $\mathbb{R}\times\mathbb{R}^d \to \mathbb{R}$, and a **space-time gradient field** is a function $\mathbb{R}\times\mathbb{R}^d \to \mathbb{R}^d$.

A function $f$ on space-time is **periodic in space** if $f(t, x+k) = f(t,x)$ for all $t$, all $x$ and all $k \in \mathbb{Z}^d$. Nothing is imposed in time.

For $T \in \mathbb{R}$, the **cylinder** is
$$
Q = (0,T) \times [0,1)^d,
$$
with the open time interval and the [[GU-Unit-Cube|unit cube]], and the **cylinder measure** is Lebesgue measure on $\mathbb{R}\times\mathbb{R}^d$ restricted to $Q$. Almost everywhere statements about $z$ are for this measure.

## Why it matters

Every integral and every almost-everywhere statement of the chapter is over $Q$, and the time-derivative measure of [[GU-BV-Function]] lives on it.

## Fidelity

The paper's $Q := (0,T)\times\mathbb{T}^d$ (`main.tex`, l. 205). The torus is modelled by the half-open cube, as in [[GU-Unit-Cube]].

- **Open time interval.** The Lebesgue integrals are the same for $(0,T)$, $(0,T]$ and $[0,T]$. The choice matters for the time-derivative measure, which may not charge $t=0$ or $t=T$ (see [[GU-BV-Function]]); jumps at the ends are carried by the traces.
- **Bare functions.** Functions $m, u, Du, V$ are given on all of $\mathbb{R}\times\mathbb{R}^d$ and are not required to be periodic; only their values on $Q$ enter. Two functions equal almost everywhere on $Q$ are distinct objects.
- **$T$ is a free real.** Nothing here forces $T>0$; that is part of [[GU-Problem-Setting]]. If $T \le 0$ the cylinder is empty.

**Point for the author.** None specific to this note (see the one on $T>0$ and $d \ge 1$ in [[GU-Problem-Setting]]).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.SpaceTime`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.SpaceTime (d : ℕ) : Type
```

## Lean dependencies

- [[GU-Unit-Cube]]
<!-- generated:end -->
