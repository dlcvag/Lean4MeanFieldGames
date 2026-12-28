---
type: "theorem"
title: "Coercivity on a bounded set"
summary: "Every operator is coercive on a nonempty bounded set."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.isCoerciveOperator_of_isBounded"]
challenge: "Challenges.AnalysisBase.Monotone.OperatorCalculus"
sources: []
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $D \subseteq X$ be bounded and nonempty, and let $A : X \to X'$ be any map. Then $A$ is [[Coercive-Operator|coercive]] on $D$.

## Why it matters

It records explicitly that [[Coercive-Operator|coercivity]] imposes no growth condition on bounded domains, so existence theorems such as [[Weak-VI-Reflexive]] and [[Strong-VI-Reflexive]] apply directly to nonempty bounded constraint sets.

## Proof idea

Nonemptiness of $D$ provides a base point $\bar v \in D$, and boundedness of $D$ makes the cobounded filter restricted to $D$ equal to the bottom filter, along which every limit holds.

## Fidelity

This result is standard for the project's filter convention and new to this project with no single source. In Lean, boundedness is `Bornology.IsBounded D`. Because `Bornology.cobounded X ⊓ 𝓟 D = ⊥` when $D$ is bounded, the `Tendsto` condition in `IsCoerciveOperator D A` holds vacuously for every map $A : X \to X'$ with no continuity or monotonicity assumption; only `D.Nonempty` is needed to exhibit the existential base point.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.OperatorCalculus`

**Lean:** `AnalysisBase.Monotone.isCoerciveOperator_of_isBounded`, in `AnalysisBase.Monotone.OperatorCalculus`

```lean
AnalysisBase.Monotone.isCoerciveOperator_of_isBounded.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set X} {A : X → StrongDual ℝ X} (hD : Bornology.IsBounded D)
  (hne : D.Nonempty) : AnalysisBase.Monotone.IsCoerciveOperator D A
```

**Proof record:** [[Coercive-Operator-On-Bounded-Set.proof]]

## Lean dependencies

- [[Coercive-Operator]]
<!-- generated:end -->
