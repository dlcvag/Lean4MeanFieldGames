---
type: "definition"
title: "Integral against a signed measure"
summary: "The integral of a function against the positive part minus the negative part of a signed measure."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Cylinder.integralSigned"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $\nu$ be a finite signed measure on space-time over the [[GU-Unit-Cube|coordinate space]] $\mathbb{R}^d$, with Jordan decomposition $\nu = \nu^+ - \nu^-$, and let $f$ be a [[GU-Cylinder|space-time field]]. Then
$$
\int f \, d\nu \;:=\; \int f \, d\nu^+ - \int f \, d\nu^- .
$$
Each of the two integrals on the right is the Bochner integral, which is taken to be $0$ when $f$ is not integrable for that part. So this is the integral of $f$ against $\nu$ when $f$ is integrable for $|\nu|=\nu^++\nu^-$, and a totalized value otherwise: for example, a nonnegative $f$ with $\int f\,d\nu^+=+\infty$ and $\nu^-=0$ gets the value $0$. Every use applies it to a continuous $f$ that is bounded on the closed cylinder and a finite $\nu$ carried by the cylinder ([[GU-BV-Function]]), where $f$ is integrable for $|\nu|$.

## Why it matters

It gives meaning to the paper's $\int_Q f\,du_t$ in Green's identity of [[GU-BV-Function]] and in the variational inequality of [[GU-VI-Solution]].

## Fidelity

The paper writes $\int_Q \mu\,du_t$ (`main.tex`, l. 334) for the integral against the measure $u_t$ and uses the Jordan decomposition notation of l. 505–507. The Lean definition is the integral against each Jordan part, with Mathlib's Bochner integral: each of the two integrals is $0$ if $f$ is not integrable for that part. It is applied only to continuous $f$ (test functions, or the continuous $\mu$ of [[GU-VI-Test-Pair]]), and to measures that are finite and carried by the bounded cylinder (see [[GU-BV-Function]]), so both integrals are honest integrals there. Mathlib's `SignedMeasure` is finite by construction.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Cylinder.integralSigned`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Cylinder.integralSigned {d : ℕ}
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d))
  (f : TimeDependentMFGChallenge.STField d) : ℝ
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
