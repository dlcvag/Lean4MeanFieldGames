---
type: "theorem"
title: "Weak variational inequality on a polytope"
summary: "A monotone operator on the convex hull of finitely many points has a weak solution."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_weak_vi_convexHull"]
challenge: "Challenges.AnalysisBase.Monotone.VariationalInequality"
task: "MONOTONE-VI-POLYTOPE"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $F \subset X$ be finite and nonempty, and let $C$ be its convex hull. If $A : X \to X'$ is [[Monotone-Operator|monotone]] on $C$, then there is $u \in C$ with $\langle A v, v - u \rangle \ge 0$ for all $v \in C$.

## Why it matters

It's the finite-dimensional core of the existence theorem, the polytope case of the Debrunner–Flor theorem.

## Proof idea

Apply a minimax theorem, Mathlib's Sion, to a payoff on finitely supported probability weights, then pass from finitely many test points to all of them by compactness.

## Fidelity

No continuity of $A$ is assumed, which is correct: monotonicity alone suffices. The source paper cites Debrunner and Flor for this case rather than proving it, and the sibling project proves it directly. $X$ needn't be complete, since everything happens in a finite-dimensional subspace.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VariationalInequality`

**Lean:** `AnalysisBase.Monotone.exists_weak_vi_convexHull`, in `AnalysisBase.Monotone.VariationalInequality`

```lean
AnalysisBase.Monotone.exists_weak_vi_convexHull.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {F : Finset X} (hF : F.Nonempty) {A : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator ((convexHull ℝ) ↑F) A) :
  ∃ u ∈ (convexHull ℝ) ↑F, ∀ v ∈ (convexHull ℝ) ↑F, 0 ≤ (A v) (v - u)
```

**Proof record:** [[Weak-VI-Polytope.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
