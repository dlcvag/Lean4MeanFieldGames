---
type: "theorem"
title: "Norm continuity implies hemicontinuity"
summary: "An operator continuous on the convex hull of a set with respect to the dual norm is hemicontinuous on that set."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual equipped with the operator norm topology, let $D \subseteq X$, and let $A : X \to X'$. If $A$ is continuous on the convex hull $\operatorname{conv} D$, then $A$ is [[Hemicontinuous-Operator|hemicontinuous]] on $D$.

## Why it matters

Norm-continuous operators are the most direct source of hemicontinuous ones, supplying the hypothesis required by [[Minty-Lemma]] and [[Strong-VI-Reflexive]] in concrete applications.

## Proof idea

For $u, v \in D$, the affine parametrization $t \mapsto (1 - t)u + tv$ maps $[0, 1]$ continuously into $\operatorname{conv} D$. Composing with $A$ gives a map continuous into $X'$, and evaluating at a fixed $w \in X$ composes with a continuous linear functional on $X'$.

## Fidelity

This result is standard and new to this project with no single source. Continuity is assumed on `convexHull ℝ D` rather than on $D$ itself: when $D$ is nonconvex, segments between points of $D$ leave $D$, so continuity on $D$ alone would not control $A$ along those segments. Moreover, `ContinuousOn` uses the subspace topology on `convexHull ℝ D` and the strong operator-norm topology on `StrongDual ℝ X`, rather than weak-star continuity.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X} {A : X → StrongDual ℝ X}
  (hA : ContinuousOn A ((convexHull ℝ) D)) : AnalysisBase.Monotone.IsHemicontinuousOperator D A
```

**Proof record:** [[Norm-Continuity-Implies-Hemicontinuity.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
<!-- generated:end -->
