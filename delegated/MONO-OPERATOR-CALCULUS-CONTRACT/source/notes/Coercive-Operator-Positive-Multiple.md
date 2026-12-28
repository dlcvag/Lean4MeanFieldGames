---
type: "theorem"
title: "Positive multiple of a coercive operator"
summary: "A strictly positive multiple of a coercive operator is coercive."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsCoerciveOperator.smul"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, let $A : X \to X'$ be [[Coercive-Operator|coercive]] on $D$, and let $c > 0$. Then $cA$ is coercive on $D$, with the same base point as $A$. The positivity of $c$ is strict.

## Why it matters

It is the scaling step in [[Monotone-Operator-Coercive-Regularization]], where the coercive operator is multiplied by the regularization parameter.

## Proof idea

The quotient for $cA$ is $c$ times the quotient for $A$, and a positive multiple of a function tending to $+\infty$ tends to $+\infty$.

## Fidelity

This is a new elementary result for the project. The hypothesis $c > 0$ cannot be weakened: for $c = 0$ the quotient is identically $0$, which does not tend to $+\infty$ unless $D$ is bounded and the condition is vacuous, and for $c < 0$ it tends to $-\infty$.
