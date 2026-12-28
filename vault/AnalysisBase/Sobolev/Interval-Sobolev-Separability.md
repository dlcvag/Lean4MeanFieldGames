---
type: "theorem"
title: "Separability of the interval Sobolev space W^{1,p}(I)"
summary: "For every open set I ⊆ ℝ and 1 ≤ p < ∞, the interval Sobolev space W^{1,p}(I) is separable."
tags: ["analysis", "sobolev", "functional-analysis", "separability"]
aliases: []
lean: ["AnalysisBase.Sobolev.Interval.separableSpace"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalBanach"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be an open set and let $1 \le p < \infty$. Then the [[Interval-Sobolev-Space|first-order Sobolev space]] $W^{1,p}(I)$ is a separable topological space.

## Why it matters

Separability for $1 \le p < \infty$ (including $p = 1$) allows countable dense approximation, Galerkin approximations, and sequential weak-* compactness in dual spaces.

## Proof idea

Because $\mathbb{R}$ has a countably generated Borel $\sigma$-algebra and Lebesgue measure restricted to $I$ is $\sigma$-finite, $L^p(I)$ is second countable for every $1 \le p < \infty$. Hence the product $L^p(I) \times_1 L^p(I)$ is second countable, and its subspace $W^{1,p}(I)$ inherits second countability and therefore separability.

## Fidelity

This formalizes the separability assertion of Brezis (2011), Proposition 8.1, printed pp. 203–204, for all $1 \le p < \infty$ (including the endpoint $p = 1$, excluding $p = \infty$).

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$, $p = 1$). No `deriv`, integrals, or divisions appear in the signature.


The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalBanach`

**Lean:** `AnalysisBase.Sobolev.Interval.separableSpace`, in `AnalysisBase.Sobolev.IntervalBanach`

```lean
AnalysisBase.Sobolev.Interval.separableSpace {I : TopologicalSpace.Opens ℝ} {p : ENNReal}
  [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
  TopologicalSpace.SeparableSpace ↥(AnalysisBase.Sobolev.Interval.W1p I p)
```

**Proof record:** [[Interval-Sobolev-Separability.proof]]

## Lean dependencies

- [[Interval-Sobolev-Space]]
<!-- generated:end -->
