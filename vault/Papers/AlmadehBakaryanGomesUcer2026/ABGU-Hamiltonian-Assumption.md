---
type: "definition"
title: "Assumption 1: the Hamiltonian"
summary: "The Hamiltonian and its momentum derivative are continuously differentiable, superlinear in the momentum, and strictly convex with positive second derivative."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.HypothesisH", "RankingMFPChallenge.HypothesisH.mk"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $H, D_pH:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$, written $H(x,p)$ and $D_pH(x,p)$. The pair satisfies **Assumption 1** if:
- $H$ is continuously differentiable on $[0,1]\times\mathbb{R}$;
- for every $x\in[0,1]$ and $p\in\mathbb{R}$, the function $q\mapsto H(x,q)$ is differentiable at $p$ with derivative $D_pH(x,p)$;
- $D_pH$ is continuously differentiable on $[0,1]\times\mathbb{R}$;
- (superlinearity) for every $x\in[0,1]$, $H(x,p)/\lvert p\rvert\to+\infty$ as $\lvert p\rvert\to\infty$;
- (strict convexity) for every $x\in[0,1]$ and $p\in\mathbb{R}$, the derivative of $q\mapsto D_pH(x,q)$ at $p$ is positive.

## Why it matters

It is assumed in every theorem of the paper. It makes the [[ABGU-Lagrangian|Lagrangian]] finite, differentiable and strictly convex, and it makes $D_pH(x,\cdot)$ a bijection of $\mathbb{R}$.

## Fidelity

This is Assumption 1 (`assump:H`), `main.tex`, l. 412–421.

- **$D_pH$ is an argument.** The Lean takes $D_pH$ as a second function and requires it to be the derivative of $H$ in $p$, so it is determined by $H$ on $[0,1]\times\mathbb{R}$.
- **Domain.** $H$ is a total function on $\mathbb{R}\times\mathbb{R}$; only its values for $x\in[0,1]$ are constrained or used.
- **Superlinearity** is pointwise in $x$, as the paper states it, and not uniform in $x$.
- **$D_{pp}H>0$** is stated with the derivative of $q\mapsto D_pH(x,q)$. Lean's derivative is $0$ where it does not exist, so a positive value forces differentiability, and it exists anyway by the third condition.
- **Regularity on a closed set.** Continuous differentiability on $[0,1]\times\mathbb{R}$ is Mathlib's `ContDiffOn`, with derivatives within that set.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.HypothesisH`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.HypothesisH (H DpH : ℝ → ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
