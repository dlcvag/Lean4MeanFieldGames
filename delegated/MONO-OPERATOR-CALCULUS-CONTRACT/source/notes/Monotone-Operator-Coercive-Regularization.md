---
type: "theorem"
title: "Coercive regularization of a monotone operator"
summary: "A monotone operator plus a positive multiple of a coercive operator is coercive."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.add_smul_coercive"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, let $\varepsilon > 0$, let $A : X \to X'$ be [[Monotone-Operator|monotone]] on $D$, and let $B : X \to X'$ be [[Coercive-Operator|coercive]] on $D$. Then $A + \varepsilon B$ is coercive on $D$. Monotonicity of $B$ is not assumed.

## Why it matters

It turns a merely monotone operator into a coercive one by adding a small coercive term, which is what the existence theorem [[Strong-VI-Reflexive]] needs. See [[Regularized-Strong-Variational-Inequality]].

## Proof idea

By [[Coercive-Operator-Positive-Multiple]], $\varepsilon B$ is coercive, and by [[Coercive-Operator-Plus-Monotone]] adding the monotone operator $A$ preserves coercivity.

## Fidelity

This is a new elementary result for the project. No uniformity in $\varepsilon$ is claimed. The base point is that of $B$.
