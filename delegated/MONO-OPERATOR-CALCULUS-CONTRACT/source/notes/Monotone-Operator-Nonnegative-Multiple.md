---
type: "theorem"
title: "Nonnegative multiple of a monotone operator"
summary: "A nonnegative scalar multiple of a monotone operator is monotone."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.smul"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $D \subseteq X$, let $A : X \to X'$ be [[Monotone-Operator|monotone]] on $D$, and let $c \ge 0$ be a real number. Then $cA$, defined by $(cA)(v) = c\,A(v)$, is monotone on $D$. The scalar $c = 0$ is allowed.

## Why it matters

Together with [[Monotone-Operator-Sum]], it shows that nonnegative combinations of monotone operators are monotone, as needed for a regularization $A + \varepsilon B$.

## Proof idea

The pairing $\langle c(Au - Av), u - v\rangle$ equals $c\langle Au - Av, u - v\rangle$, a product of two nonnegative numbers.

## Fidelity

This is a new elementary result for the project. The hypothesis $c \ge 0$ is needed: a negative $c$ reverses every strict monotonicity inequality, so $cA$ is not monotone whenever some pairing of $A$ is strictly positive. The operator $0 \cdot A$ is the zero operator, which is monotone.
