---
type: "theorem"
title: "Strong variational inequality for a regularized operator"
summary: "A monotone hemicontinuous operator plus a positive multiple of a monotone, coercive, hemicontinuous one has a strong solution."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_strong_vi_regularized"]
task: "MONO-OPERATOR-CALCULUS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a reflexive real normed space, meaning that the canonical map of $X$ into its double dual $X''$ is surjective, and let $K \subseteq X$ be closed and convex. Let $A : X \to X'$ be [[Monotone-Operator|monotone]] and [[Hemicontinuous-Operator|hemicontinuous]] on $K$, let $B : X \to X'$ be monotone, [[Coercive-Operator|coercive]] and hemicontinuous on $K$, and let $\varepsilon > 0$. Then there is $u \in K$ with
$$
\langle A u + \varepsilon B u,\, v - u\rangle \ge 0 \qquad\text{for all } v \in K.
$$

## Why it matters

Coercivity is not needed for $A$ itself: a small coercive monotone perturbation gives existence for the perturbed problem. This is the regularization step used to approach monotone problems, such as in the existence theory for mean-field games.

## Proof idea

The operator $A + \varepsilon B$ is monotone by [[Monotone-Operator-Sum]] and [[Monotone-Operator-Nonnegative-Multiple]], hemicontinuous by [[Hemicontinuous-Operator-Sum]] and [[Hemicontinuous-Operator-Scalar-Multiple]], and coercive by [[Monotone-Operator-Coercive-Regularization]]. Now apply [[Strong-VI-Reflexive]].

## Fidelity

This is a direct corollary of [[Strong-VI-Reflexive]] for the sum operator. It adds no completeness hypothesis, and no separate hypothesis that $K$ is nonempty: coercivity of $B$ requires a base point in $K$, so $K$ is nonempty. The statement assumes only reflexivity through surjectivity of the canonical map, as in [[Strong-VI-Reflexive]]; completeness then follows. Hemicontinuity of $B$ is assumed explicitly because $\varepsilon B$ inherits it from $B$, not from monotonicity.
