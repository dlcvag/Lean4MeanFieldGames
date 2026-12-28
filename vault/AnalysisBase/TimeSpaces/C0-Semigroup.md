---
type: "definition"
title: "Strongly continuous semigroup"
summary: "A one-parameter family of bounded linear operators on a real normed space satisfying the semigroup law on [0, ∞) and strong continuity."
tags: ["semigroups", "functional-analysis", "time-spaces"]
aliases: ["C0 semigroup", "strongly continuous semigroup"]
lean: ["AnalysisBase.TimeSpaces.IsC0Semigroup", "AnalysisBase.TimeSpaces.IsC0Semigroup.mk"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space. A family $S : \mathbb{R} \to \mathcal{L}(X, X)$ of bounded linear operators on $X$ is a *strongly continuous* ($C_0$) *semigroup* if:

1. $S(0) = I$, where $I$ is the identity operator on $X$;
2. $S(t + s) = S(t) \circ S(s)$ for all $t, s \ge 0$;
3. for every $u \in X$, the orbit map $t \mapsto S(t) u$ is continuous on $[0, \infty)$.

## Why it matters

Strongly continuous semigroups provide the abstract evolution framework for linear time-dependent PDEs such as the heat, transport, and Fokker–Planck equations, where $S(t) u_0$ represents the solution at time $t \ge 0$ starting from initial data $u_0$.

## Proof idea

This is a structure definition packaging the three semigroup axioms on $[0, \infty)$.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4.1, Definition (i) and conditions (4)–(6)). In Lean, `S` is typed as a total function `ℝ → X →L[ℝ] X` whose values for $t < 0$ are unconstrained so that real calculus and Bochner integration apply directly without subtype coercions, and completeness of $X$ is omitted from the predicate.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.TimeSpaces.IsC0Semigroup`, in `AnalysisBase.Spec.TimeSpaces.Semigroup`

```lean
AnalysisBase.TimeSpaces.IsC0Semigroup.{u_1} {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (S : ℝ → X →L[ℝ] X) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
