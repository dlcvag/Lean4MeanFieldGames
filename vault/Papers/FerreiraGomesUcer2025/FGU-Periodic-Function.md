---
type: "definition"
title: "Periodic function on $\\mathbb{R}^d$"
summary: "A function on the coordinate space that is invariant under integer translations."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Periodic.IsPeriodic"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a set. A function $f : \mathbb{R}^d \to X$ on the [[FGU-Unit-Cube|coordinate space]] is **periodic** if $f(x + k) = f(x)$ for every $x \in \mathbb{R}^d$ and every $k \in \mathbb{Z}^d$.

## Why it matters

It encodes functions on the torus $\mathbb{T}^d$ as functions on $\mathbb{R}^d$. The Hamiltonian, the potential and the test functions all use it.

## Fidelity

The paper works on $\mathbb{T}^d$ directly (`prob.smfg`), so this encodes its domain rather than restating a definition. Periodicity is exact, at every point, not almost everywhere.

The previous version here allowed only real-valued $f$. This one allows any codomain $X$, in any universe. The statements use it only for real-valued functions: the potential $V$, the test functions, and $x \mapsto H(x,p,m)$.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Periodic.IsPeriodic`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Periodic.IsPeriodic.{u_1} {d : ℕ} {X : Type u_1}
  (f : StationaryMFGChallenge.Point d → X) : Prop
```

## Lean dependencies

- [[FGU-Unit-Cube]]
<!-- generated:end -->
