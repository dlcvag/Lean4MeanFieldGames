---
type: "theorem"
title: "Restriction of a hemicontinuous operator"
summary: "A hemicontinuous operator stays hemicontinuous on every subset of its domain."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsHemicontinuousOperator.mono"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $A : X \to X'$ be [[Hemicontinuous-Operator|hemicontinuous]] on $D \subseteq X$, and let $D' \subseteq D$. Then $A$ is hemicontinuous on $D'$. The sets need not be convex.

## Why it matters

It lets a hemicontinuous operator be used on a smaller constraint set without re-proving the hypothesis.

## Proof idea

Hemicontinuity is required for each pair of endpoints $u, v$ in the set and each test vector $w$, and a pair from $D'$ is a pair from $D$.

## Fidelity

This is a new elementary result for the project. It restricts only the endpoints of the tested segments. The segments themselves may leave $D'$ and $D$, and $A$ is a total map, so the result is the same for convex and nonconvex sets.
