---
type: "definition"
title: "The half-open unit cube"
summary: "The fundamental cell over which all integrals and Lp conditions are taken."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Periodic.UnitCube", "StationaryMFGChallenge.Periodic.cubeMeasure", "StationaryMFGChallenge.Point", "StationaryMFGChallenge.Field", "StationaryMFGChallenge.Periodic.MemLpPer"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

For $d \in \mathbb{N}$, a **point** is an element of $\mathbb{R}^d$, written in coordinates $x = (x_1, \dots, x_d)$, and $\mathbb{R}^d$ carries the sup norm $\Vert x \Vert_\infty = \max_i |x_i|$. A **field** is a function $\mathbb{R}^d \to \mathbb{R}$.

The **unit cube** is $Q = [0,1)^d \subseteq \mathbb{R}^d$, and the **cube measure** is Lebesgue measure restricted to $Q$. In this chapter, every integral is with respect to the cube measure, and *almost every $x$* means almost every $x$ for the cube measure. For $p \in [0,\infty]$ and a function $f$ from $\mathbb{R}^d$ to a normed space, $f \in L^p(Q)$ means that $f$ is almost everywhere strongly measurable for the cube measure and has finite $L^p$ norm for it. Such a condition says nothing about $f$ outside $Q$, or about periodicity.

## Why it matters

It stands for the torus in every integral and $L^p$ condition of the paper's theorems, and fixes the types and the norm that every other definition of the chapter uses.

## Fidelity

The paper integrates over $\mathbb{T}^d$. The half-open cube is a fundamental domain, so it has the same integrals for periodic functions.

- **Abbreviations.** `Point d` is `Fin d → ℝ`, `Field d` is `Point d → ℝ`, `cubeMeasure d` is `volume.restrict (UnitCube d)`, and `MemLpPer p f` is Mathlib's `MemLp f p (cubeMeasure d)`. They add no meaning. The previous version here wrote `MemLp` out directly and had no such names. Despite its name, `MemLpPer` doesn't assert periodicity.
- **Sup norm.** Mathlib's norm on `Fin d → ℝ` is the sup norm, where the paper's $|p|$ is Euclidean. The two are equivalent in each dimension, so topology, smoothness and $L^p$ membership are unchanged. The effect on the growth bounds is recorded in [[FGU-Power-Growth-Assumption]].
- **Any exponent.** `MemLpPer` accepts every $p \in [0,\infty]$, including $p < 1$. The chapter uses only $p = 1$, $p = \infty$ and the [[FGU-Exponents|exponents]] $\bar\beta, \bar\gamma, \bar\beta' > 1$.
- **Totalized integral.** Mathlib's integral of a function that isn't integrable is $0$. The previous version put integrability inside each definition that integrates. This version doesn't always: see [[FGU-Weak-Partial-Derivative]] and [[FGU-Strong-Transport-Condition]]. [[FGU-Weak-Solution]] does require it.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Periodic.UnitCube`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Periodic.UnitCube (d : ℕ) : Set (StationaryMFGChallenge.Point d)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
