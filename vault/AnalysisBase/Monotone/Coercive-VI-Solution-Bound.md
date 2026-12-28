---
type: "theorem"
title: "A priori bound for solutions of a coercive variational inequality"
summary: "On a convex set, every solution of the weak variational inequality for a coercive operator lies in a fixed ball."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_vi"]
challenge: "Challenges.AnalysisBase.Monotone.CoerciveBound"
task: "MONOTONE-COERCIVE-VI-BOUND"
sources: []
authored_by: ["claude"]
---

## Statement

Let $K\subseteq X$ be convex and $A: X\to X'$ [[Coercive-Operator|coercive]] on $K$. Then there is $R$ such that every $u\in K$ with $\langle Av,v-u\rangle\ge0$ for all $v\in K$ satisfies $\|u\|\le R$.

## Why it matters

This is the a priori bound that every existence argument for coercive variational inequalities uses to restrict to a bounded set, such as the weak variational inequality [[Exists-Weak-VI-Of-Regularized-Strong-VI]]. Monotonicity is not needed.

## Proof idea

Convexity puts the midpoint of $u$ and the base point in $K$, and the inequality tested there is the hypothesis of [[Coercive-Single-Midpoint-Bound]].

## Fidelity

The inequality is the weak (Minty) form, with $A$ evaluated at the test point $v$, as in `exists_weak_vi`. A project lemma; the Lean proof is adapted from the paper formalization (FerreiraGomesUcer2025).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.CoerciveBound`

**Lean:** `AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_vi`, in `AnalysisBase.Monotone.CoerciveBound`

```lean
AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_vi.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hK : Convex ℝ K) {A : X → StrongDual ℝ X}
  (h : AnalysisBase.Monotone.IsCoerciveOperator K A) :
  ∃ R, ∀ u ∈ K, (∀ v ∈ K, 0 ≤ (A v) (v - u)) → ‖u‖ ≤ R
```

**Proof record:** [[Coercive-VI-Solution-Bound.proof]]

## Lean dependencies

- [[Coercive-Operator]]
<!-- generated:end -->
