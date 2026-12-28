---
type: "definition"
title: "Assumption 3: growth of the Lagrangian's derivative"
summary: "The velocity derivative of the Lagrangian grows at most like a power of the velocity."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.HypothesisLGrowth", "RankingMFPChallenge.HypothesisLGrowth.mk", "RankingMFPChallenge.HypothesisLGrowth.c", "RankingMFPChallenge.HypothesisLGrowth.l"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $H:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$, with $D_vL$ the [[ABGU-Lagrangian|velocity derivative of its Lagrangian]]. **Assumption 3** for $H$ consists of constants $c>0$ and $l>1$ such that, for every $x\in[0,1]$ and $v\in\mathbb{R}$,
$$
\lvert D_vL(x,v)\rvert \le c\,\lvert v\rvert^{\,l-1} + c .
$$

## Why it matters

It is a hypothesis of [[ABGU-Theorem-Existence-Weak]]. In the paper it bounds the operator of the regularized problem and fixes the exponent of the regularization.

## Fidelity

This is Assumption 3 (`assump:L-growth`), `main.tex`, l. 959–965.

- **Constants are data.** The constants $c$ and $l$ are fields, so the assumption is a structure carrying them, as in the project's form for bundled hypotheses.
- **On $L$, not on $H$.** The assumption is on $D_vL$, as in the paper (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 8). $D_vL$ is computed from $H$.
- **Real powers.** $|v|^{l-1}$ is Mathlib's real power, with $0^{l-1}=0$ since $l>1$.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.HypothesisLGrowth`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.HypothesisLGrowth (H : ℝ → ℝ → ℝ) : Type
```

## Lean dependencies

- [[ABGU-Lagrangian]]
<!-- generated:end -->
