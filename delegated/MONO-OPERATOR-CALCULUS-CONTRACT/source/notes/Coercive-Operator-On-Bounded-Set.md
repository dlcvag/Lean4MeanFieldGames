---
type: "theorem"
title: "Coercivity on a bounded set"
summary: "Every operator is coercive on a nonempty bounded set."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.isCoerciveOperator_of_isBounded"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$ be bounded and nonempty, and let $A : X \to X'$ be any map. Then $A$ is [[Coercive-Operator|coercive]] on $D$.

## Why it matters

It records that coercivity is no restriction on bounded domains, so existence theorems for variational inequalities with a coercivity hypothesis cover the bounded case as well, for example [[Strong-VI-Reflexive]].

## Proof idea

Choose any base point $\bar v \in D$, which exists since $D$ is nonempty. Within the bounded set $D$ the norm never tends to infinity, so the filter at infinity restricted to $D$ is the bottom filter, and every limit statement along it holds.

## Fidelity

This is a new elementary result for the project, and it is a feature of the definition rather than a deep fact. The condition is vacuous: it asserts nothing about $A$. Nonemptiness is needed, since the definition requires a base point in $D$, so the empty set is never coercive. No continuity or monotonicity of $A$ is assumed.
