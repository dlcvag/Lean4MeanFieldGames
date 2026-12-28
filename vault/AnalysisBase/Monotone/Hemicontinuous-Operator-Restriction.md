---
type: "theorem"
title: "Restriction of a hemicontinuous operator"
summary: "A hemicontinuous operator remains hemicontinuous on every subset of its domain."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsHemicontinuousOperator.mono"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D' \subseteq D \subseteq X$, and let $A : X \to X'$ be [[Hemicontinuous-Operator|hemicontinuous]] on $D$. Then $A$ is hemicontinuous on $D'$.

## Why it matters

It lets hemicontinuity be transferred immediately to any smaller subset of the domain without rechecking continuity along segments.

## Proof idea

Hemicontinuity on a set tests continuity of $t \mapsto \langle A((1 - t)u + tv), w \rangle$ on $[0, 1]$ for endpoints $u, v$ in that set and $w \in X$; endpoints in $D'$ also lie in $D$.

## Fidelity

This result is standard and new to this project with no single source. Under `IsHemicontinuousOperator`, only the segment endpoints $u, v$ are restricted to $D$ or $D'$, while $A : X \to X'$ is a total map and neither $D$ nor $D'$ is assumed convex. When $D'$ is nonconvex, the tested segments $(1 - t)u + tv$ can leave $D'$ (and even $D$), which matches what `IsHemicontinuousOperator D A` already controls.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsHemicontinuousOperator.mono`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsHemicontinuousOperator.mono.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D D' : Set X} {A : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsHemicontinuousOperator D A) (h : D' ⊆ D) :
  AnalysisBase.Monotone.IsHemicontinuousOperator D' A
```

**Proof record:** [[Hemicontinuous-Operator-Restriction.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
<!-- generated:end -->
