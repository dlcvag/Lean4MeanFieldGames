---
type: "theorem"
title: "Sum of monotone operators"
summary: "The pointwise sum of two operators monotone on a set is monotone on it."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.add"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, and let $A, B : X \to X'$ both be [[Monotone-Operator|monotone]] on $D$. Then the pointwise sum $A + B$, defined by $(A+B)(v) = A(v) + B(v)$ in $X'$, is monotone on $D$.

## Why it matters

It is the first step in assembling operators for variational inequalities from monotone pieces, for example in the regularized problem of [[Regularized-Strong-Variational-Inequality]].

## Proof idea

The pairing is linear in the operator, so $\langle (A+B)u - (A+B)v, u - v\rangle$ is the sum of the two nonnegative pairings for $A$ and $B$.

## Fidelity

This is a new elementary result for the project. No convexity, closedness or coercivity is assumed, and the domain $D$ may be any set.
