---
type: "definition"
title: "The exponents of the stationary problem"
summary: "The density, gradient and potential exponents determined by the growth constants."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Hamiltonian.betaBar", "StationaryMFGChallenge.Hamiltonian.gammaBar", "StationaryMFGChallenge.Hamiltonian.betaBar'"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $\alpha > 1$ and $\beta > 0$, the range of the growth constants in the paper. Put
$$
\bar\beta = \beta + 1, \qquad \bar\gamma = \frac{\alpha (\beta + 1)}{\beta}, \qquad \bar\beta' = \frac{\beta + 1}{\beta}.
$$
All three exceed $1$, and $\bar\beta'$ is the conjugate exponent of $\bar\beta$.

The Lean definitions take any real $\alpha$ and $\beta$, and use Lean's convention that division by $0$ is $0$. So at $\beta = 0$ they give $\bar\gamma = \bar\beta' = 0$, which are not exponents, and $\bar\beta'$ is then not the conjugate of $\bar\beta = 1$. Outside the range above the formulas are only a total extension, not the paper's exponents, and no statement uses them there: every statement that supplies $\alpha$ and $\beta$ assumes $\alpha > 1$ and $\beta > 0$.

## Why it matters

The solutions are found in $L^{\bar\beta} \times W^{1,\bar\gamma}$, for potentials in $L^{\bar\beta'}$.

## Fidelity

These are `eq:gamma`, with no difference in meaning, and the three definitions are unchanged from the previous version here apart from their namespace. The paper defines $\bar\beta'$ as a conjugate exponent, and Lean states the resulting formula. Division by $0$ is $0$ in Lean, but $\beta > 0$ in every assumption that supplies $\beta$. When $\alpha > 1$ and $\beta > 0$, all three exceed $1$. The statements pass them through `ENNReal.ofReal`, which is harmless for positive values. The three definitions share this note because they are one display in the paper.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Hamiltonian.betaBar`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Hamiltonian.betaBar (β : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
