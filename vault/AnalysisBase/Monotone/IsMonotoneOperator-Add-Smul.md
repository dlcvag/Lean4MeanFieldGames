---
type: "theorem"
title: "Monotonicity of a nonnegative monotone perturbation"
summary: "Adding a nonnegative scalar multiple of a monotone operator to a monotone operator preserves monotonicity."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.add_smul"]
challenge: "Challenges.AnalysisBase.Monotone.VanishingRegularization"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $K \subseteq X$, let $A, B : X \to X'$ be [[Monotone-Operator|monotone]] on $K$, and let $c \in \mathbb{R}$ satisfy $c \ge 0$. Then the pointwise operator $A + cB$, defined by $(A + cB)(v) = A(v) + c\,B(v)$ in $X'$, is monotone on $K$.

## Why it matters

It supplies monotonicity of the regularized operator $A + \varepsilon_n B$ for every $\varepsilon_n \ge 0$ in [[Weak-VI-Of-Regularized-Strong-VI]].

## Proof idea

For $v_1, v_2 \in K$, the difference pairing for $A + cB$ expands as $\langle A v_1 - A v_2, v_1 - v_2 \rangle + c \langle B v_1 - B v_2, v_1 - v_2 \rangle$, which is nonnegative since both pairings and $c$ are nonnegative.

## Fidelity

This result is standard and new to this project with no single source. Addition and scalar multiplication are pointwise on total maps `X → StrongDual ℝ X`, the scalar $c = 0$ is allowed, and no geometric or topological assumptions are placed on $K$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VanishingRegularization`

**Lean:** `AnalysisBase.Monotone.IsMonotoneOperator.add_smul`, in `AnalysisBase.Monotone.VanishingRegularization`

```lean
AnalysisBase.Monotone.IsMonotoneOperator.add_smul.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {K : Set X} {A B : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator K A)
  (hB : AnalysisBase.Monotone.IsMonotoneOperator K B) {c : ℝ} (hc : 0 ≤ c) :
  AnalysisBase.Monotone.IsMonotoneOperator K (A + c • B)
```

**Proof record:** [[IsMonotoneOperator-Add-Smul.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
