---
type: "theorem"
title: "Sum of monotone operators"
summary: "The pointwise sum of two operators monotone on a set is monotone on that set."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.add"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, and let $A, B : X \to X'$ be [[Monotone-Operator|monotone]] on $D$. Then the pointwise sum $A + B$, defined by $(A + B)(v) = A(v) + B(v)$ in $X'$, is monotone on $D$.

## Why it matters

It is a basic building block for assembling monotone operators from simpler monotone pieces, such as in the coercive regularization of [[Regularized-Strong-Variational-Inequality]].

## Proof idea

By linearity of the dual pairing in the functional argument, $\langle (A + B)u - (A + B)v, u - v \rangle$ splits into $\langle A u - A v, u - v \rangle + \langle B u - B v, u - v \rangle$, which is a sum of two nonnegative numbers.

## Fidelity

This result is standard and new to this project with no single source. Operators are total maps $X \to X'$, addition $A + B$ is Mathlib's pointwise addition on `X → StrongDual ℝ X`, and no convexity, closedness or nonemptiness of $D$ is assumed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsMonotoneOperator.add`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsMonotoneOperator.add.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A B : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator D A)
  (hB : AnalysisBase.Monotone.IsMonotoneOperator D B) :
  AnalysisBase.Monotone.IsMonotoneOperator D (A + B)
```

**Proof record:** [[Monotone-Operator-Sum.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
