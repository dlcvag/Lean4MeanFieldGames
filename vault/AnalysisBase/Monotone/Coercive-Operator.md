---
type: "definition"
title: "Coercive operator"
summary: "The normalized pairing of an operator tends to infinity along a set."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsCoerciveOperator"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its dual, and let $A : X \to X'$. Then $A$ is **coercive on** $D \subseteq X$ if there is $\bar v \in D$ such that $\langle A v - A \bar v, v - \bar v \rangle / \Vert v \Vert \to +\infty$ as $\Vert v \Vert \to \infty$ with $v \in D$. If $D$ is bounded, this condition holds for any $\bar v \in D$.

## Why it matters

It replaces boundedness of the domain in existence theorems.

## Fidelity

This matches part (b) of the definition in Ferreira, Gomes and Üçer (2025). The limit is along the cobounded filter restricted to $D$. On a bounded set that filter is empty, so the limit holds vacuously and a nonempty bounded set always qualifies. That is intended, since the bounded case is the Debrunner–Flor setting, and the Statement says so. An empty $D$ never qualifies. The division by $\Vert v \Vert$ doesn't matter near infinity.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.IsCoerciveOperator`, in `AnalysisBase.Spec.Monotone.Basic`

```lean
AnalysisBase.Monotone.IsCoerciveOperator.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (D : Set X) (A : X → StrongDual ℝ X) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
