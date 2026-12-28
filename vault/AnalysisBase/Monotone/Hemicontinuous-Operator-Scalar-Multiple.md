---
type: "theorem"
title: "Scalar multiple of a hemicontinuous operator"
summary: "Every real scalar multiple of a hemicontinuous operator is hemicontinuous."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsHemicontinuousOperator.smul"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, let $A : X \to X'$ be [[Hemicontinuous-Operator|hemicontinuous]] on $D$, and let $c \in \mathbb{R}$. Then the pointwise scalar multiple $cA$ is hemicontinuous on $D$.

## Why it matters

Together with [[Hemicontinuous-Operator-Sum]], it shows that arbitrary real linear combinations of hemicontinuous operators remain hemicontinuous.

## Proof idea

For $u, v \in D$ and $w \in X$, the map $t \mapsto \langle (cA)((1 - t)u + tv), w \rangle$ is $c$ times a real-valued function continuous on $[0, 1]$.

## Fidelity

This result is standard and new to this project with no single source. Unlike [[Monotone-Operator-Nonnegative-Multiple]] and [[Coercive-Operator-Positive-Multiple]], `c : ℝ` is an explicit binder with no sign condition. Operators are total maps `X → StrongDual ℝ X`, and no convexity or nonemptiness of $D$ is assumed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsHemicontinuousOperator.smul`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsHemicontinuousOperator.smul.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A : X → StrongDual ℝ X} (c : ℝ)
  (hA : AnalysisBase.Monotone.IsHemicontinuousOperator D A) :
  AnalysisBase.Monotone.IsHemicontinuousOperator D (c • A)
```

**Proof record:** [[Hemicontinuous-Operator-Scalar-Multiple.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
<!-- generated:end -->
