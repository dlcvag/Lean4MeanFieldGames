---
type: "theorem"
title: "Positive multiple of a coercive operator"
summary: "A strictly positive real multiple of a coercive operator is coercive."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsCoerciveOperator.smul"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, let $A : X \to X'$ be [[Coercive-Operator|coercive]] on $D$, and let $c \in \mathbb{R}$ satisfy $c > 0$. Then the pointwise scalar multiple $cA$ is coercive on $D$.

## Why it matters

It provides the positive scaling step for coercive perturbations in [[Monotone-Operator-Coercive-Regularization]].

## Proof idea

Using a base point $\bar v \in D$ for $A$, the normalized pairing for $cA$ equals $c$ times that for $A$, and multiplying by $c > 0$ preserves divergence to $+\infty$.

## Fidelity

This result is standard and new to this project with no single source. Strict positivity $c > 0$ is essential on unbounded domains, since $c = 0$ makes the quotient identically zero and $c < 0$ sends it to $-\infty$. As in [[Coercive-Operator-Plus-Monotone]], the proof reuses the base point of $A$, whereas the Lean conclusion states the existential predicate `IsCoerciveOperator D (c • A)`.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsCoerciveOperator.smul`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsCoerciveOperator.smul.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A : X → StrongDual ℝ X} {c : ℝ} (hc : 0 < c)
  (hA : AnalysisBase.Monotone.IsCoerciveOperator D A) :
  AnalysisBase.Monotone.IsCoerciveOperator D (c • A)
```

**Proof record:** [[Coercive-Operator-Positive-Multiple.proof]]

## Lean dependencies

- [[Coercive-Operator]]
<!-- generated:end -->
