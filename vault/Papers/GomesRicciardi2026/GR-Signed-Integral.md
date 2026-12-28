---
type: "definition"
title: "Integral against a signed measure, and the absolutely continuous part"
summary: "The integral against a finite signed measure by its Jordan decomposition, and the density of its absolutely continuous part."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.integralSigned", "GomesRicciardiChallenge.timeDerivAC"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

For a finite signed measure $\tau$ on [[GR-Box-And-Cylinder|space-time]] with Jordan decomposition $\tau=\tau^+-\tau^-$, and a function $f$, the **integral** of $f$ against $\tau$ is $\int f\,d\tau^+-\int f\,d\tau^-$.

The **absolutely continuous density** $\tau^{ac}$ is the Radon–Nikodym derivative of $\tau$ with respect to Lebesgue measure on $\mathbb{R}\times\mathbb{R}^N$: the density of the absolutely continuous part of its Lebesgue decomposition. It is defined up to a null set.

## Why it matters

The time derivative $u_t$ of a [[GR-Anisotropic-BV|value function]] is a signed measure. Its integral enters the Green identity in time, and its absolutely continuous part $u_t^{ac}$ the equality case of the Hamilton–Jacobi equation in a [[GR-Weak-Solution|weak solution]].

## Fidelity

The paper writes $\iint\varphi\,du_t$ and $u_t^{ac}$ (l. 800). Lean's integral of a function that is not integrable against $\tau^\pm$ is $0$, so each use of this integral in the challenge is with a bounded continuous test function, against which the integral exists.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.integralSigned`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.integralSigned {N : ℕ}
  (τ : MeasureTheory.SignedMeasure (GomesRicciardiChallenge.SpaceTime N))
  (f : GomesRicciardiChallenge.SpaceTime N → ℝ) : ℝ
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->
