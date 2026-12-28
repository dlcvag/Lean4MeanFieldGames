---
type: "theorem"
title: "Coercivity under adding a monotone operator"
summary: "Adding an operator monotone on the set preserves coercivity, with the same base point."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsCoerciveOperator.add_monotone"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, let $A : X \to X'$ be [[Coercive-Operator|coercive]] on $D$, and let $B : X \to X'$ be [[Monotone-Operator|monotone]] on $D$. Then $A + B$ is coercive on $D$, with the same base point $\bar v \in D$ as for $A$. Monotonicity of $A$ is not assumed.

## Why it matters

It shows that a monotone perturbation cannot destroy coercivity. It is the key step in [[Monotone-Operator-Coercive-Regularization]].

## Proof idea

With the base point $\bar v$ of $A$, the quotient for $A + B$ is the quotient for $A$ plus $\langle Bv - B\bar v, v - \bar v\rangle / \Vert v \Vert$, and the latter is nonnegative on $D$ by monotonicity of $B$. A function bounded below by one tending to $+\infty$ also tends to $+\infty$.

## Fidelity

This is a new elementary result for the project. The coercivity here is the project definition of [[Coercive-Operator]]: the limit is along the cobounded filter restricted to $D$. It is vacuous when $D$ is bounded (see [[Coercive-Operator-On-Bounded-Set]]), and the result then holds trivially, provided $D$ is nonempty, which the hypothesis on $A$ already gives.
