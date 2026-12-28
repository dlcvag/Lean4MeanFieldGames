---
type: "definition"
title: "Assumption 2: the boundary densities"
summary: "The initial and terminal densities are continuously differentiable and positive on the unit interval, with integral one."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.HypothesisData", "RankingMFPChallenge.HypothesisData.mk"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $m_0,m_T:\mathbb{R}\to\mathbb{R}$. The pair satisfies **Assumption 2** if:
- $m_0$ and $m_T$ are continuously differentiable on $[0,1]$;
- $m_0(x)>0$ and $m_T(x)>0$ for every $x\in[0,1]$;
- $\int_0^1 m_0(x)\,dx = 1$ and $\int_0^1 m_T(x)\,dx = 1$.

## Why it matters

It is assumed in every theorem of the paper. It makes the [[ABGU-Reference-Potential|reference potential]] an admissible competitor: increasing in $x$, equal to $0$ at $x=0$ and to $1$ at $x=1$.

## Fidelity

This is Assumption 2 (`assump:positivity`), `main.tex`, l. 465–467.

- **Domain.** $m_0$, $m_T$ are total functions on $\mathbb{R}$; only their values on $[0,1]$ are constrained or used.
- **Positivity** is on the closed interval $[0,1]$.
- **Integrals.** Both integrands are continuous on $[0,1]$, so the integrals are honest.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.HypothesisData`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.HypothesisData (m₀ mT : ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
