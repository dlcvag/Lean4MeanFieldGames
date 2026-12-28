---
type: "theorem"
title: "Restriction of a monotone operator"
summary: "A monotone operator remains monotone on every subset of its domain."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneOperator.mono"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D' \subseteq D \subseteq X$, and let $A : X \to X'$ be [[Monotone-Operator|monotone]] on $D$. Then $A$ is monotone on $D'$.

## Why it matters

It allows a monotone operator to be restricted to a smaller constraint set, such as a closed convex subset or a finite-dimensional polytope inside its domain, without re-proving monotonicity.

## Proof idea

Monotonicity on a set requires nonnegativity of $\langle A u - A v, u - v \rangle$ for all pairs $u, v$ in that set, and every pair in $D'$ belongs to $D$.

## Fidelity

This result is standard and new to this project with no single source. In Lean, $A : X \to X'$ is a total map and `IsMonotoneOperator D A` only constrains pairs of points in $D$; neither convexity nor nonemptiness of $D$ or $D'$ is assumed, and when $D'$ has at most one point the conclusion holds vacuously.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.IsMonotoneOperator.mono`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.IsMonotoneOperator.mono.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D D' : Set X} {A : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator D A) (h : D' ⊆ D) :
  AnalysisBase.Monotone.IsMonotoneOperator D' A
```

**Proof record:** [[Monotone-Operator-Restriction.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
