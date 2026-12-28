---
type: "theorem"
title: "Norm continuity implies hemicontinuity"
summary: "An operator continuous from the norm to the dual norm on the convex hull of a set is hemicontinuous on the set."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, and let $A : X \to X'$, where $X'$ carries its dual norm topology. If $A$ is continuous on the convex hull $\operatorname{conv} D$, then $A$ is [[Hemicontinuous-Operator|hemicontinuous]] on $D$. That is, for all $u, v \in D$ and $w \in X$ the map $t \mapsto \langle A((1-t)u + tv), w\rangle$ is continuous on $[0,1]$.

## Why it matters

Continuous operators are the main source of hemicontinuous ones, so this supplies the hypothesis of [[Minty-Lemma]] and [[Strong-VI-Reflexive]] in concrete applications.

## Proof idea

For $u, v \in D$ the segment $t \mapsto (1-t)u + tv$, $t \in [0,1]$, is continuous and lies in $\operatorname{conv} D$. Composing it with $A$ is continuous into $X'$, and evaluation at $w$ is a continuous linear functional on $X'$.

## Fidelity

This is a new elementary result for the project. The hypothesis is continuity on $\operatorname{conv} D$, not on $D$. Continuity on $D$ alone does not suffice when $D$ is not convex, because the tested segments then pass through points outside $D$ where $A$ is uncontrolled. The topology on $X'$ is the dual-norm topology, which is the strong one: weak or weak-star continuity is not assumed.
