---
type: "definition"
title: "The Hamilton-Jacobi condition for strong solutions"
summary: "An inequality almost everywhere, with equality where the density is positive."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_HJB"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $V, m, u : \mathbb{R}^d \to \mathbb{R}$ be [[FGU-Unit-Cube|fields]], let $Du$ be a [[FGU-Partial-Derivative|gradient field]], and let $\widetilde H$ be the [[FGU-Extended-Hamiltonian|extension]] of $H$ to zero mass. The **Hamilton–Jacobi condition** is that for almost every $x$ in the [[FGU-Unit-Cube|unit cube]],
$$
\widetilde H(x, Du(x), m(x)) \le V(x) - u(x),
$$
in $\mathbb{R} \cup \{\infty\}$, and for almost every $x$ in the unit cube, if $m(x) > 0$ then equality holds.

## Why it matters

It's the first half of being a strong solution. The inequality rules out $\widetilde H = \infty$ almost everywhere.

## Fidelity

This is `def:hjb-strong`, written as $\widetilde H \le V - u$ where the paper has $u + H - V \le 0$. That is the same, and it's the only sensible reading when $H = \infty$.

The condition is that of the previous version here, where it was called `IsStrongSolutionHJB`. The only change is that $Du$ is now a gradient field, so `Du x` replaces `fun i => Du i x`. It has no integral, so the totalized integral doesn't affect it.

Nothing here links $Du$ to $u$, or requires $m \ge 0$. The theorems supply both through [[FGU-Solution-Regularity]]. Where $m(x) < 0$, $\widetilde H$ is the limit at zero mass.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_HJB`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_HJB {d : ℕ}
  (V : StationaryMFGChallenge.Field d)
  (H : StationaryMFGChallenge.Point d → StationaryMFGChallenge.Point d → ℝ → ℝ)
  (Du : StationaryMFGChallenge.Gradient d) (m u : StationaryMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[FGU-Partial-Derivative]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
