---
type: "theorem"
title: "Completeness of the interval Sobolev space W^{1,p}(I)"
summary: "For every open set I ⊆ ℝ and 1 ≤ p ≤ ∞, the weak-derivative graph is closed in L^p(I) ×₁ L^p(I), and W^{1,p}(I) is a complete real Banach space."
tags: ["analysis", "sobolev", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.Sobolev.Interval.weakDerivGraph_isClosed", "AnalysisBase.Sobolev.Interval.w1p_complete"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalBanach"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be an open set and $1 \le p \le \infty$. Then the weak-derivative graph defining the [[Interval-Sobolev-Space|first-order Sobolev space]] $W^{1,p}(I)$ is closed in $L^p(I) \times_1 L^p(I)$, and consequently $W^{1,p}(I)$ equipped with its norm $\lVert u \rVert_{L^p(I)} + \lVert u' \rVert_{L^p(I)}$ is a complete real Banach space.

## Why it matters

Completeness makes $W^{1,p}(I)$ a Banach space for every $1 \le p \le \infty$ (including the endpoints $p = 1$ and $p = \infty$ and unbounded intervals $I$), and is the basis for [[Interval-Sobolev-Reflexivity]] and [[Interval-Sobolev-Separability]].

## Proof idea

For each test function $\varphi \in C_c^1(I)$, both $\varphi$ and $\varphi'$ are continuous with compact support, hence lie in $L^q(I)$ for the conjugate exponent $q$ (even when $I$ is unbounded). Therefore the linear functional $(u, g) \mapsto \int_I u \varphi' + \int_I g \varphi$ is continuous on $L^p(I) \times_1 L^p(I)$ for all $1 \le p \le \infty$. The weak-derivative graph is the intersection of the kernels of these continuous linear functionals over all $\varphi \in C_c^1(I)$, hence is closed in the complete space $L^p(I) \times_1 L^p(I)$, and therefore complete.

## Fidelity

This formalizes the Banach-space (completeness) part of Brezis (2011), Proposition 8.1, printed pp. 203–204. The Lean statement holds for every open set `I : Opens ℝ` and every `p : ℝ≥0∞` with `Fact (1 ≤ p)` (covering all bounded and unbounded intervals and both endpoints $p = 1$ and $p = \infty$).

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$, $p = 2$). No `deriv`, unguarded integrals, or divisions appear in the theorem signatures.


The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalBanach`

**Lean:** `AnalysisBase.Sobolev.Interval.weakDerivGraph_isClosed`, in `AnalysisBase.Sobolev.IntervalBanach`

```lean
AnalysisBase.Sobolev.Interval.weakDerivGraph_isClosed (I : TopologicalSpace.Opens ℝ) (p : ENNReal)
  [Fact (1 ≤ p)] : IsClosed ↑(AnalysisBase.Sobolev.Interval.weakDerivGraph I p)
```

**Proof record:** [[Interval-Sobolev-Completeness.proof]]

## Lean dependencies

- [[Interval-Sobolev-Space]]
<!-- generated:end -->
