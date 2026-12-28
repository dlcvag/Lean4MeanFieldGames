---
type: "definition"
title: "Infinitesimal generator of a semigroup"
summary: "The unbounded linear operator defined by the right-hand derivative at t = 0 of a one-parameter operator family, together with its graph characterization."
tags: ["semigroups", "functional-analysis", "time-spaces"]
aliases: ["semigroup generator", "infinitesimal generator"]
lean: ["AnalysisBase.TimeSpaces.semigroupGenerator", "AnalysisBase.TimeSpaces.mem_semigroupGenerator_graph_iff"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space and let $S : \mathbb{R} \to \mathcal{L}(X, X)$ be a family of bounded linear operators. The *infinitesimal generator* of $S$ is the partially defined linear operator $A : D(A) \subseteq X \to X$ with domain
$$D(A) = \left\{ u \in X \;\middle|\; \lim_{t \to 0^+} t^{-1}(S(t) u - u) \text{ exists in } X \right\}$$
and action
$$A u = \lim_{t \to 0^+} t^{-1}(S(t) u - u) \quad \text{for } u \in D(A).$$
Equivalently, a pair $(u, v) \in X \times X$ belongs to the graph of $A$ if and only if $t^{-1}(S(t) u - u) \to v$ in $X$ as $t \to 0^+$.

## Why it matters

The infinitesimal generator converts the abstract semigroup evolution $t \mapsto S(t) u$ into the linear differential equation $\dot{u} = A u$, connecting semigroup theory directly to differential operators in PDE.

## Proof idea

Linearity of each $S(t)$ and uniqueness of limits in the Hausdorff space $X$ along the right-hand neighborhood filter $\mathcal{N}_>(0)$ ensure that $D(A)$ is a linear subspace and $A$ is a well-defined linear map on $D(A)$, yielding both the `LinearPMap` construction and its graph characterization.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4.1, Definitions (8)–(9)). Scalar division $(S(t)u - u)/t$ is written as $t^{-1} \cdot (S(t)u - u)$, and `semigroupGenerator` is defined as a Mathlib `LinearPMap` without requiring semigroup hypotheses in its type.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.TimeSpaces.semigroupGenerator`, in `AnalysisBase.Spec.TimeSpaces.Semigroup`

```lean
AnalysisBase.TimeSpaces.semigroupGenerator.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (S : ℝ → X →L[ℝ] X) : X →ₗ.[ℝ] X
```

## Lean dependencies

None with notes.
<!-- generated:end -->
