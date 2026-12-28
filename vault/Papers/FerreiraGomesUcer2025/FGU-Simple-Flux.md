---
type: "definition"
title: "The flux under simple power growth"
summary: "The product m DpH for positive mass, and zero otherwise."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.JsimpleExt"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

For $D_pH$ as in [[FGU-Regularity-H]], on the [[FGU-Unit-Cube|coordinate space]], the **simple flux** at $(x,p,m)$ is $m \, D_pH(x,p,m)$ if $m > 0$, and $0$ if $m \le 0$.

## Why it matters

It's the flux in the transport equation of the simple power-growth theorem.

## Fidelity

This is the function $J$ in `rmk:implied-a`, which notes that the bound in `onH.powergrowth` forces the limit at $0$ to vanish. Values at $m < 0$ don't matter where the theorem uses it, since its solutions have $m \ge 0$ almost everywhere. The previous version here was called `simpleFlux`, with the same body, and only the name changed.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.JsimpleExt`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.JsimpleExt {d : ℕ}
  (DpH :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d)
  (x p : StationaryMFGChallenge.Point d) (m : ℝ) : StationaryMFGChallenge.Point d
```

## Lean dependencies

- [[FGU-Unit-Cube]]
<!-- generated:end -->
