---
type: "definition"
title: "Integral against a signed measure on space-time"
summary: "The integral of a function against the positive part minus the negative part of a finite signed measure."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.integralSigned"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $\nu$ be a finite signed measure on [[ABGU-Rectangle|space-time]] $\mathbb{R}\times\mathbb{R}$, with Jordan decomposition $\nu=\nu^+-\nu^-$, and let $f:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$. Define
$$
\int f\,d\nu := \int f\,d\nu^+ - \int f\,d\nu^- ,
$$
where each integral on the right is taken to be $0$ if $f$ is not integrable for that measure. If $f$ is integrable for $\nu^+$ and for $\nu^-$, that is, for the total variation $|\nu|$, this is the integral of $f$ against $\nu$. Otherwise it is only a convention: for $\nu$ the Lebesgue measure of $(0,1)\times(0,1)$ and $f(t,x)=1/x$ for $x>0$, the value is $0$ and the integral is $+\infty$.

## Why it matters

It gives meaning to the paper's $\int_\Omega f\,D_t\varphi$ and $\int_\Omega f\,D_x\varphi$ in [[ABGU-BV-Rectangle]] and [[ABGU-Weak-Solution]].

## Fidelity

The paper writes $\int_\Omega f\,D_t\varphi$ for the integral against the measure $D_t\varphi$ (`main.tex`, l. 370–382). The Lean integrates against each Jordan part with Mathlib's Bochner integral, which is $0$ if $f$ is not integrable for that part. It is applied to measures that are finite and carried by the bounded open rectangle, and to functions continuous on the closed rectangle, hence bounded there, so both integrals are honest. Mathlib's `SignedMeasure` is finite by construction.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.integralSigned`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.integralSigned (ν : MeasureTheory.SignedMeasure RankingMFPChallenge.SpaceTime)
  (f : RankingMFPChallenge.SpaceTime → ℝ) : ℝ
```

## Lean dependencies

- [[ABGU-Rectangle]]
<!-- generated:end -->
