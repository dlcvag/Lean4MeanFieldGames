---
type: "theorem"
title: "Scalar multiple of a hemicontinuous operator"
summary: "Every real multiple of a hemicontinuous operator is hemicontinuous."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsHemicontinuousOperator.smul"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, let $A : X \to X'$ be [[Hemicontinuous-Operator|hemicontinuous]] on $D$, and let $c$ be any real number. Then $cA$ is hemicontinuous on $D$. There is no sign condition on $c$.

## Why it matters

Together with [[Hemicontinuous-Operator-Sum]], it shows that real linear combinations of hemicontinuous operators are hemicontinuous.

## Proof idea

The map $t \mapsto \langle cA((1-t)u + tv), w\rangle$ is $c$ times a map continuous on $[0,1]$.

## Fidelity

This is a new elementary result for the project. Unlike [[Monotone-Operator-Nonnegative-Multiple]], no sign restriction is needed, because continuity is not affected by the sign of the scalar.
