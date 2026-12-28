---
type: "theorem"
title: "Reflexivity of the interval Sobolev space W^{1,p}(I)"
summary: "For every open set I ⊆ ℝ and 1 < p < ∞, the interval Sobolev space W^{1,p}(I) is reflexive."
tags: ["analysis", "sobolev", "functional-analysis", "reflexivity"]
aliases: []
lean: ["AnalysisBase.Sobolev.Interval.reflexive"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalBanach"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be an open set and let $1 < p < \infty$. Then the [[Interval-Sobolev-Space|first-order Sobolev space]] $W^{1,p}(I)$ is reflexive: the canonical evaluation map from $W^{1,p}(I)$ into its strong bidual $(W^{1,p}(I))^{**}$ is surjective.

## Why it matters

Reflexivity of $W^{1,p}(I)$ for $1 < p < \infty$ guarantees via Kakutani's and Eberlein–Šmulian's theorems that bounded sequences in $W^{1,p}(I)$ have weakly convergent subsequences, which is essential for the direct method of the calculus of variations and weak existence theory for 1D boundary value problems.

## Proof idea

Because Lebesgue measure restricted to $I$ is $\sigma$-finite (even when $I$ is unbounded) and $1 < p < \infty$, $L^p(I)$ is reflexive. Hence the product $L^p(I) \times L^p(I)$ and its topologically isomorphic $\ell^1$-normed copy $L^p(I) \times_1 L^p(I)$ are reflexive. Since $W^{1,p}(I)$ is a closed linear subspace of $L^p(I) \times_1 L^p(I)$ by [[Interval-Sobolev-Completeness]], it is reflexive.

## Fidelity

This formalizes the reflexivity assertion of Brezis (2011), Proposition 8.1, printed pp. 203–204. Reflexivity is stated via surjectivity of Mathlib's `NormedSpace.inclusionInDoubleDual ℝ (W1p I p)`, matching the library's convention across `AnalysisBase`. Both strict inequalities $1 < p$ and $p \ne \top$ are required, matching Brezis.

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$, $p = 2$). No `deriv`, integrals, or divisions appear in the signature.


The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalBanach`

**Lean:** `AnalysisBase.Sobolev.Interval.reflexive`, in `AnalysisBase.Sobolev.IntervalBanach`

```lean
AnalysisBase.Sobolev.Interval.reflexive {I : TopologicalSpace.Opens ℝ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp : 1 < p) (hp_top : p ≠ ⊤) :
  Function.Surjective
    ⇑(NormedSpace.inclusionInDoubleDual ℝ ↥(AnalysisBase.Sobolev.Interval.W1p I p))
```

**Proof record:** [[Interval-Sobolev-Reflexivity.proof]]

## Lean dependencies

- [[Interval-Sobolev-Space]]
<!-- generated:end -->
