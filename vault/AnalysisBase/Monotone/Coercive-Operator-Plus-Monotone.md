---
type: "theorem"
title: "Coercivity under adding a monotone operator"
summary: "Adding an operator monotone on a set preserves coercivity on that set."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsCoerciveOperator.add_monotone"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, let $A : X \to X'$ be [[Coercive-Operator|coercive]] on $D$, and let $B : X \to X'$ be [[Monotone-Operator|monotone]] on $D$. Then the pointwise sum $A + B$ is coercive on $D$.

## Why it matters

It shows that adding a monotone operator cannot destroy coercivity, which is the perturbation step behind [[Monotone-Operator-Coercive-Regularization]].

## Proof idea

Choose a base point $\bar v \in D$ witnessing coercivity of $A$. For $v \in D$, monotonicity of $B$ gives $\langle B v - B \bar v, v - \bar v \rangle / \Vert v \Vert \ge 0$, so the normalized pairing for $A + B$ at $\bar v$ dominates that for $A$ and therefore tends to $+\infty$ along $D$.

## Fidelity

This result is standard and new to this project with no single source. Monotonicity of $A$ is not assumed. Although the proof reuses the base point $\bar v \in D$ witnessing `IsCoerciveOperator D A`, the Lean conclusion states only `IsCoerciveOperator D (A + B)`, which existentially quantifies the base point. When $D$ is bounded, `Bornology.cobounded X ⊓ 𝓟 D` is the bottom filter, and coercivity of $A$ supplies nonemptiness of $D$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsCoerciveOperator.add_monotone`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsCoerciveOperator.add_monotone.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A B : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsCoerciveOperator D A)
  (hB : AnalysisBase.Monotone.IsMonotoneOperator D B) :
  AnalysisBase.Monotone.IsCoerciveOperator D (A + B)
```

**Proof record:** [[Coercive-Operator-Plus-Monotone.proof]]

## Lean dependencies

- [[Coercive-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
