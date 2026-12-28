---
type: "theorem"
title: "Density and closedness of a semigroup generator"
summary: "The infinitesimal generator of a contraction semigroup on a real Banach space is densely defined and closed."
tags: ["semigroups", "functional-analysis", "time-spaces"]
aliases: ["semigroup generator dense and closed"]
lean: ["AnalysisBase.TimeSpaces.semigroupGenerator_dense_and_isClosed"]
challenge: "Challenges.AnalysisBase.TimeSpaces.SemigroupGenerator"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real Banach space, let $S : \mathbb{R} \to \mathcal{L}(X, X)$ be a [[Contraction-Semigroup|contraction semigroup]] on $X$, and let $A$ be its [[Semigroup-Generator|infinitesimal generator]]. Then:

1. The domain $D(A)$ is dense in $X$.
2. $A$ is a closed linear operator, meaning that its graph is closed in $X \times X$.

## Why it matters

Density and closedness are two of the core structural conditions in the Hille–Yosida characterization of contraction semigroup generators, and closedness is needed to upgrade algebraic inverses of $\lambda I - A$ to bounded resolvent operators via the Closed Graph Theorem.

## Proof idea

For density, given $u \in X$ and $t > 0$, the Bochner averages $t^{-1} \int_0^t S(s) u \, ds$ belong to $D(A)$ (since shifting the integral by $r > 0$ yields a difference quotient converging to $t^{-1}(S(t) u - u)$ as $r \to 0^+$) and converge to $S(0) u = u$ as $t \to 0^+$ by strong continuity. For closedness, if $(u_k, A u_k) \to (u, v)$ in $X \times X$, passing to the limit in the fundamental theorem of calculus identity $S(t) u_k - u_k = \int_0^t S(s) A u_k \, ds$ yields $S(t) u - u = \int_0^t S(s) v \, ds$ for all $t \ge 0$; dividing by $t$ and letting $t \to 0^+$ gives $(u, v)$ in the graph of $A$.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 2). Sequential closedness of the graph coincides with topological closedness `LinearPMap.IsClosed` in the metric space $X \times X$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.SemigroupGenerator`

**Lean:** `AnalysisBase.TimeSpaces.semigroupGenerator_dense_and_isClosed`, in `AnalysisBase.TimeSpaces.SemigroupGenerator`

```lean
AnalysisBase.TimeSpaces.semigroupGenerator_dense_and_isClosed.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X}
  (hS : AnalysisBase.TimeSpaces.IsContractionSemigroup S) :
  Dense ↑(AnalysisBase.TimeSpaces.semigroupGenerator S).domain ∧
    (AnalysisBase.TimeSpaces.semigroupGenerator S).IsClosed
```

**Proof record:** [[Semigroup-Generator-Dense-And-Closed.proof]]

## Lean dependencies

- [[Contraction-Semigroup]]
- [[Semigroup-Generator]]
<!-- generated:end -->
