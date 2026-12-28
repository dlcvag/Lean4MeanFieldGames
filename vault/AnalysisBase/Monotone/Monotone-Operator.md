---
type: "definition"
title: "Monotone operator"
summary: "The pairing of differences of an operator with differences of points is nonnegative."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its dual, and let $A : X \to X'$. Then $A$ is **monotone on** $D \subseteq X$ if $\langle A v_1 - A v_2, v_1 - v_2 \rangle \ge 0$ for all $v_1, v_2 \in D$.

## Why it matters

It's the structure behind the Lasry–Lions condition, and the hypothesis of the abstract existence theorems for mean-field games.

## Fidelity

Ferreira, Gomes and Üçer (2025), Section on monotone operators, part (a) of the definition, takes $A$ defined on a convex domain in a reflexive Banach space. Here $A$ is total, the condition is only on $D$, and neither convexity nor reflexivity is part of the definition. Theorems assume them where needed.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.IsMonotoneOperator`, in `AnalysisBase.Spec.Monotone.Basic`

```lean
AnalysisBase.Monotone.IsMonotoneOperator.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (D : Set X) (A : X → StrongDual ℝ X) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
