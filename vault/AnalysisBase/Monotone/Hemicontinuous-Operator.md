---
type: "definition"
title: "Hemicontinuous operator"
summary: "Pairings of an operator are continuous along segments."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsHemicontinuousOperator"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its dual, and let $A : X \to X'$. Then $A$ is **hemicontinuous on** $D \subseteq X$ if for all $u, v \in D$ and $w \in X$, the map $t \mapsto \langle A((1-t)u + tv), w \rangle$ is continuous on $[0, 1]$.

## Why it matters

It's the weak continuity that turns a weak variational inequality into a strong one.

## Fidelity

This matches part (c) of the definition in Ferreira, Gomes and Üçer (2025). Lean's `ContinuousOn` is continuity relative to $[0,1]$. When $D$ isn't convex, the segment can leave $D$, and the condition then concerns values of $A$ outside $D$. The theorems here all assume $K$ is convex, so this doesn't arise in them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.IsHemicontinuousOperator`, in `AnalysisBase.Spec.Monotone.Basic`

```lean
AnalysisBase.Monotone.IsHemicontinuousOperator.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (D : Set X) (A : X → StrongDual ℝ X) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
