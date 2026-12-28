---
type: "definition"
title: "Contraction semigroup"
summary: "A strongly continuous semigroup of bounded linear operators with operator norm at most 1 for all t ≥ 0."
tags: ["semigroups", "functional-analysis", "time-spaces"]
aliases: ["contraction semigroup"]
lean: ["AnalysisBase.TimeSpaces.IsContractionSemigroup", "AnalysisBase.TimeSpaces.IsContractionSemigroup.mk"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space. A family $S : \mathbb{R} \to \mathcal{L}(X, X)$ of bounded linear operators on $X$ is a *contraction semigroup* if it is a [[C0-Semigroup|strongly continuous semigroup]] and satisfies
$$\|S(t)\|_{\mathcal{L}(X, X)} \le 1 \quad \text{for all } t \ge 0.$$

## Why it matters

Contraction semigroups capture dissipative linear evolution problems (including the heat equation and dissipative parabolic systems) and are characterized precisely by the Hille–Yosida theorem in terms of their infinitesimal generators.

## Proof idea

This structure extends `IsC0Semigroup` with the uniform operator-norm bound $\|S(t)\| \le 1$ on $[0, \infty)$.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4.1, Definition (ii) and condition (7)). As in [[C0-Semigroup]], `S` is total on $\mathbb{R}$ with unconstrained values for $t < 0$ and completeness of $X$ is not required in the predicate.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.TimeSpaces.IsContractionSemigroup`, in `AnalysisBase.Spec.TimeSpaces.Semigroup`

```lean
AnalysisBase.TimeSpaces.IsContractionSemigroup.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (S : ℝ → X →L[ℝ] X) : Prop
```

## Lean dependencies

- [[C0-Semigroup]]
<!-- generated:end -->
