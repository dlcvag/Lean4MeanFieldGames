---
type: "theorem"
title: "Restriction of a monotone operator"
summary: "A monotone operator stays monotone on every subset of its domain."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.mono"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $A : X \to X'$ be [[Monotone-Operator|monotone]] on $D \subseteq X$, and let $D' \subseteq D$. Then $A$ is monotone on $D'$.

## Why it matters

It lets a monotone operator be used on a smaller constraint set, such as a closed convex subset of its original domain, without re-proving the hypothesis.

## Proof idea

The monotonicity inequality is required only for pairs of points of the set, so it holds for pairs from $D'$ because they are pairs from $D$.

## Fidelity

This is a new elementary result for the project, with no counterpart in the source paper. The Lean statement is exactly the one above: $A$ is a total map, no convexity is assumed, and $D'$ may be empty.
