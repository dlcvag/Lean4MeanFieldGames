---
type: "definition"
title: "Strong solution"
summary: "The Hamilton-Jacobi and transport conditions together, with regularity stated separately."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Solutions.Strong.IsStrongSolution"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $V, m, u : \mathbb{R}^d \to \mathbb{R}$ be [[FGU-Unit-Cube|fields]], let $H$ be a Hamiltonian, let $J$ be a supplied flux, and let $Du$ be a [[FGU-Partial-Derivative|gradient field]]. The triple $(m, u, Du)$ is a **strong solution for $V$, $H$ and $J$** if:
- the [[FGU-Strong-HJB-Condition|Hamilton–Jacobi condition]] holds for $V$, $H$, $Du$, $m$ and $u$;
- the [[FGU-Strong-Transport-Condition|transport condition]] holds for $J$, $Du$ and $m$.

No regularity of $m$ or $u$, no sign of $m$, and no relation between $Du$ and $u$ is part of this definition. The theorems state those separately, as [[FGU-Solution-Regularity]].

## Why it matters

It's the first half of the conclusion of the first two main theorems.

## Fidelity

These are the two equations of `def:strong`. The paper's definition also has the candidate conditions: the function spaces, $m \ge 0$, and that the gradient is the weak gradient of $u$. Whether the equations together with [[FGU-Solution-Regularity]] give exactly `def:strong` needs checking by a person against the paper.

**Weaker than the previous version: the candidate conditions are gone.** The previous version here contained $m, u \in L^1(Q)$, $m \ge 0$ almost everywhere, and that each component of $Du$ is the weak derivative of $u$. They were added on 4 November (`docs/SPEC_CHANGES.md`) to answer an audit. This version is the two equations only. So the predicate alone again accepts the audit's spurious example: $H = J = 0$, $m = 1$, a periodic step function $u = V$, and $Du = 0$, where $Du$ isn't the gradient of $u$. It also inherits the loss of $m \in L^1(Q)$ in [[FGU-Strong-Transport-Condition]].

**What compensates.** Both theorems that conclude a strong solution conclude [[FGU-Solution-Regularity]] for the same $(m, u, Du)$, which gives the stronger $m \in L^{\bar\beta}(Q)$, $m \ge 0$, and $Du$ as the [[FGU-Sobolev-Gradient|Sobolev gradient]] of $u$ with exponent $\bar\gamma$. So the theorems lose nothing, but this definition alone isn't the paper's notion of a strong solution, and must not be quoted without the regularity.

The data assumptions (H1), (H2) and (H3) remain external: the theorems supply them through their hypotheses, with [[FGU-Extended-Hamiltonian]] and [[FGU-Limiting-Flux]] or [[FGU-Simple-Flux]] giving the boundary values. This predicate doesn't certify a supplied flux as the extension of $m D_pH$.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Solutions.Strong.IsStrongSolution`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Solutions.Strong.IsStrongSolution {d : ℕ}
  (V : StationaryMFGChallenge.Field d)
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (J :
    StationaryMFGChallenge.Point d →
      StationaryMFGChallenge.Point d → ℝ → StationaryMFGChallenge.Point d)
  (Du : StationaryMFGChallenge.Gradient d) (m u : StationaryMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[FGU-Partial-Derivative]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
