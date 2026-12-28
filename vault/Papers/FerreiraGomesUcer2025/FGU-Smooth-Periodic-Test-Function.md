---
type: "definition"
title: "Smooth periodic test function"
summary: "A periodic function on the coordinate space that is infinitely differentiable."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Periodic.SmoothPeriodic", "StationaryMFGChallenge.Periodic.SmoothPeriodic.mk", "StationaryMFGChallenge.Periodic.SmoothPeriodic.toFun"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

A **test function** is a [[FGU-Periodic-Function|periodic]] [[FGU-Unit-Cube|field]] $\varphi : \mathbb{R}^d \to \mathbb{R}$ of class $C^\infty$. It need not be analytic.

## Why it matters

These test the transport equation and define weak derivatives. They represent $C^\infty(\mathbb{T}^d)$.

## Fidelity

The paper's test class is $C^\infty(\mathbb{T}^d)$, in `def:transport-strong`.

- **Form.** `SmoothPeriodic d` is a structure holding a function `toFun` and two proofs, with a coercion to functions. The previous version here was a predicate on functions with the same two conditions. Quantifying over the structure is the same as quantifying over functions that satisfy the predicate, so the test class is unchanged. This is argued here, not proved in Lean.
- **Smoothness.** The exponent is written `((⊤ : ℕ∞) : ℕ∞ω)`, which is $C^\infty$, as before, and not Mathlib's analytic class.
- **Unnamed instance.** The coercion `CoeFun (SmoothPeriodic d) (fun _ => Field d)` is an instance in `Definitions.lean` with a generated name, which no note names. It only lets $\varphi(x)$ be written for `φ.toFun x`.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Periodic.SmoothPeriodic`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Periodic.SmoothPeriodic (d : ℕ) : Type
```

## Lean dependencies

- [[FGU-Periodic-Function]]
- [[FGU-Unit-Cube]]
<!-- generated:end -->
