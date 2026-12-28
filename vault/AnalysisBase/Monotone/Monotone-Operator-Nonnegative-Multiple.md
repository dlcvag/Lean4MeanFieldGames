---
type: "theorem"
title: "Nonnegative multiple of a monotone operator"
summary: "A nonnegative real multiple of a monotone operator is monotone."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.smul"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$, let $A : X \to X'$ be [[Monotone-Operator|monotone]] on $D$, and let $c \in \mathbb{R}$ satisfy $c \ge 0$. Then the pointwise scalar multiple $cA$, defined by $(cA)(v) = c\,A(v)$ in $X'$, is monotone on $D$.

## Why it matters

Together with [[Monotone-Operator-Sum]], it shows that nonnegative linear combinations of monotone operators are monotone, including positive perturbations $\varepsilon B$ in [[Regularized-Strong-Variational-Inequality]].

## Proof idea

For $u, v \in D$, the pairing $\langle (cA)u - (cA)v, u - v \rangle$ equals $c \langle A u - A v, u - v \rangle$, which is nonnegative as the product of two nonnegative real numbers.

## Fidelity

This result is standard and new to this project with no single source. Scalar multiplication `c • A` is pointwise on total maps `X → StrongDual ℝ X`. The case $c = 0$ is included and yields the zero operator; negative scalars are excluded because they reverse strict monotonicity inequalities. No assumptions are placed on $D$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsMonotoneOperator.smul`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsMonotoneOperator.smul.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A : X → StrongDual ℝ X} {c : ℝ} (hc : 0 ≤ c)
  (hA : AnalysisBase.Monotone.IsMonotoneOperator D A) :
  AnalysisBase.Monotone.IsMonotoneOperator D (c • A)
```

**Proof record:** [[Monotone-Operator-Nonnegative-Multiple.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
