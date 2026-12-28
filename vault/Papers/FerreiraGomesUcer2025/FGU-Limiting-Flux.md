---
type: "definition"
title: "The continuous flux extension at zero mass"
summary: "A flux J equal to m DpH for positive mass, with a continuous extension to zero mass."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.ContinuousFluxExtension", "StationaryMFGChallenge.Hamiltonian.ContinuousFluxExtension.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $D_pH$ be as in [[FGU-Regularity-H]], and let $J : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be a function on the [[FGU-Unit-Cube|coordinate space]]. Then $J$ is a **continuous flux extension** of $D_pH$, which is condition **(H3)**, if:
- $J(x,p,m) = m \, D_pH(x,p,m)$ for all $x$ and $p$ and all $m > 0$;
- for almost every $x$ in the [[FGU-Unit-Cube|unit cube]] and all $p$, $m \, D_pH(x,p,m) \to J(x,p,0)$ as $m \to 0^+$;
- for almost every $x$ in the unit cube, $(p,m) \mapsto J(x,p,m)$ is continuous on $\mathbb{R}^d \times [0,\infty)$.

The limit $J(x,p,0)$ need not vanish.

## Why it matters

It gives meaning to the flux $m D_pH$ where the density vanishes, in the congestion case, where the limit can be nonzero.

## Fidelity

This is (H3), `a:mDpHat0`. There, $J$ is determined by $D_pH$. Here it's a function supplied with the assumption, and these clauses pin it down at $m \ge 0$ for almost every $x$. The first clause holds at every $x$, which loses nothing, because anyone applying the theorem can define $J$ by this formula for positive mass. Values at $m < 0$ are unconstrained and irrelevant. No measurability of $J$ is assumed.

The previous version here was called `LimitingFlux`. The three clauses are the same, and only the name changed. The note keeps its identifier.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.ContinuousFluxExtension`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.ContinuousFluxExtension {d : ℕ}
  (DpH J :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d) :
  Prop
```

## Lean dependencies

- [[FGU-Unit-Cube]]
<!-- generated:end -->
