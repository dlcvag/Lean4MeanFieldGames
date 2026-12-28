---
type: "theorem"
title: "Sum of hemicontinuous operators"
summary: "The pointwise sum of two operators hemicontinuous on a set is hemicontinuous on it."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsHemicontinuousOperator.add"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, and let $A, B : X \to X'$ both be [[Hemicontinuous-Operator|hemicontinuous]] on $D$. Then $A + B$ is hemicontinuous on $D$.

## Why it matters

It keeps the hemicontinuity hypothesis of [[Minty-Lemma]] and [[Strong-VI-Reflexive]] through the construction of a regularized operator, as in [[Regularized-Strong-Variational-Inequality]].

## Proof idea

For fixed $u, v \in D$ and $w \in X$, the map $t \mapsto \langle (A+B)((1-t)u + tv), w\rangle$ is the sum of two maps continuous on $[0,1]$.

## Fidelity

This is a new elementary result for the project. No convexity or monotonicity is assumed.
