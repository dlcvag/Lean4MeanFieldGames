---
type: "theorem"
title: "Coercive regularization of a monotone operator"
summary: "A monotone operator plus a positive multiple of a coercive operator is coercive."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.add_smul_coercive"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, let $\varepsilon \in \mathbb{R}$ satisfy $\varepsilon > 0$, let $A : X \to X'$ be [[Monotone-Operator|monotone]] on $D$, and let $B : X \to X'$ be [[Coercive-Operator|coercive]] on $D$. Then the pointwise operator $A + \varepsilon B$ is coercive on $D$.

## Why it matters

It turns a merely monotone operator into a coercive one by adding a small positive multiple of a coercive operator, enabling the regularization method in [[Regularized-Strong-Variational-Inequality]].

## Proof idea

By [[Coercive-Operator-Positive-Multiple]], $\varepsilon B$ is coercive on $D$, and by [[Coercive-Operator-Plus-Monotone]] adding the monotone operator $A$ preserves coercivity, up to commutativity of pointwise addition.

## Fidelity

This result is standard and new to this project with no single source. Note that $B$ is not assumed monotone here: coercivity of $B$ and monotonicity of $A$ suffice for coercivity of $A + \varepsilon B$. Coercivity holds for each fixed $\varepsilon > 0$, with no uniformity as $\varepsilon \downarrow 0$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsMonotoneOperator.add_smul_coercive`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsMonotoneOperator.add_smul_coercive.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X} {A B : X → StrongDual ℝ X} {ε : ℝ}
  (hε : 0 < ε) (hA : AnalysisBase.Monotone.IsMonotoneOperator D A)
  (hB : AnalysisBase.Monotone.IsCoerciveOperator D B) :
  AnalysisBase.Monotone.IsCoerciveOperator D (A + ε • B)
```

**Proof record:** [[Monotone-Operator-Coercive-Regularization.proof]]

## Lean dependencies

- [[Coercive-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
