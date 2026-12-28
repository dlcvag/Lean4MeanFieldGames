---
type: "definition"
title: "The Hamilton–Jacobi inequality in the sense of distributions"
summary: "The inequality -u_t + H <= 0 tested against nonnegative functions with compact support in time."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.HJDistributional", "TimeDependentMFGChallenge.HJDistributional.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T \in \mathbb{R}$, let $Q=(0,T)\times[0,1)^d$ be the [[GU-Cylinder|cylinder]], let $H:(\mathbb{R}\times\mathbb{R}^d)\times\mathbb{R}^d\times\mathbb{R}\to\mathbb{R}$, let $m$ be a space-time [[GU-Unit-Cube|field]] and $Du$ a gradient field, and let $\nu$ be a finite signed measure on space-time (the time derivative $u_t$ of a [[GU-BV-Function|bounded-variation datum]]).

The inequality $-u_t+H(t,x,Du,m)\le0$ holds **in the sense of distributions** if $H(\cdot,Du,m)$ is integrable on $Q$ and
$$
\int_Q H(t,x,Du,m)\,\varphi\,dxdt \le \int \varphi\,d\nu
$$
for every [[GU-Test-Function|$C^1$ test function]] $\varphi\ge0$, periodic in space, for which there are $a>0$ and $b\lt T$ such that $\varphi(t,x)=0$ unless $a\le t\le b$. The right side is the [[GU-Signed-Integral|integral for a signed measure]].

## Why it matters

It is the first line of `def:hjb-strong` as the paper writes it. [[GU-MFG-Solution]] states the pair of conditions that the paper says is equivalent, and [[GU-Distributional-HJ-Equivalence]] proves the equivalence.

## Fidelity

This is the first inequality of `def:hjb-strong` in Definition 1.1 (`main.tex`, l. 252–264).

- **Integrability.** The paper doesn't state it, but $H(\cdot,Du,m)$ must be locally integrable to be a distribution. Here it is integrable on $Q$, which follows from Assumption 2 for every MFG-solution, by [[GU-Distributional-HJ-Equivalence]].
- **Test functions.** They are $C^1$, where distributions are usually tested with $C^\infty$ functions. Both sides are continuous for uniform convergence on a fixed compact set, so by mollification the two classes give the same inequality. This is argued here, not proved in Lean.
- **Support.** A support that is compact in $(0,T)\times\mathbb{T}^d$ is exactly one that stays away from $t=0$ and $t=T$, since the torus is compact.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.HJDistributional`, in `Papers.GomesUcer2026.Spec.Supplementary`

```lean
TimeDependentMFGChallenge.HJDistributional {d : ℕ} (T : ℝ)
  (H : TimeDependentMFGChallenge.SpaceTime d → TimeDependentMFGChallenge.Point d → ℝ → ℝ)
  (m : TimeDependentMFGChallenge.STField d) (Du : TimeDependentMFGChallenge.STGradient d)
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d)) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Signed-Integral]]
- [[GU-Test-Function]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
