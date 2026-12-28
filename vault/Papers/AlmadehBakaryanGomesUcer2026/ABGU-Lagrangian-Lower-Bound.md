---
type: "definition"
title: "Assumption 4: lower bound on the Lagrangian"
summary: "The Lagrangian is bounded below by a power of the velocity."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.HypothesisLLowerBound", "RankingMFPChallenge.HypothesisLLowerBound.mk", "RankingMFPChallenge.HypothesisLLowerBound.c", "RankingMFPChallenge.HypothesisLLowerBound.κ"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $H:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$, with [[ABGU-Lagrangian|Lagrangian]] $L$. **Assumption 4** for $H$ consists of constants $c>0$ and $\kappa>1$ such that, for every $x\in[0,1]$ and $v\in\mathbb{R}$,
$$
L(x,v) \ge \frac{\lvert v\rvert^{\kappa}}{c} - c .
$$

## Why it matters

It is a hypothesis of [[ABGU-Theorem-Existence-Weak]]. In the paper it gives the a priori estimates on the regularized solutions.

## Fidelity

This is Assumption 4 (`assump:low_bnd_L`), `main.tex`, l. 972–978.

- **Constants are data,** as in [[ABGU-Lagrangian-Growth]]. Its constant $c$ is its own, and need not be that of Assumption 3.
- **On $L$,** as in the paper (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 8).
- **Real powers.** $|v|^\kappa$ is Mathlib's real power.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.HypothesisLLowerBound`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.HypothesisLLowerBound (H : ℝ → ℝ → ℝ) : Type
```

## Lean dependencies

- [[ABGU-Lagrangian]]
<!-- generated:end -->
