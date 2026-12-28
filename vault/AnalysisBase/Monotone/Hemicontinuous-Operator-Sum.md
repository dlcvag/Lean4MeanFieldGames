---
type: "theorem"
title: "Sum of hemicontinuous operators"
summary: "The pointwise sum of two operators hemicontinuous on a set is hemicontinuous on that set."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsHemicontinuousOperator.add"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, and let $A, B : X \to X'$ be [[Hemicontinuous-Operator|hemicontinuous]] on $D$. Then the pointwise sum $A + B$ is hemicontinuous on $D$.

## Why it matters

It preserves the hemicontinuity hypothesis needed by [[Minty-Lemma]] and [[Strong-VI-Reflexive]] when adding operators, as in [[Regularized-Strong-Variational-Inequality]].

## Proof idea

For fixed $u, v \in D$ and $w \in X$, the scalar function $t \mapsto \langle (A + B)((1 - t)u + tv), w \rangle$ is the pointwise sum of two functions continuous on $[0, 1]$.

## Fidelity

This result is standard and new to this project with no single source. Addition `A + B` is pointwise on total maps `X → StrongDual ℝ X`, continuity on $[0, 1]$ is Mathlib's `ContinuousOn` for the subspace topology on `Set.Icc 0 1`, and neither convexity of $D$ nor monotonicity is assumed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsHemicontinuousOperator.add`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsHemicontinuousOperator.add.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A B : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsHemicontinuousOperator D A)
  (hB : AnalysisBase.Monotone.IsHemicontinuousOperator D B) :
  AnalysisBase.Monotone.IsHemicontinuousOperator D (A + B)
```

**Proof record:** [[Hemicontinuous-Operator-Sum.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
<!-- generated:end -->
