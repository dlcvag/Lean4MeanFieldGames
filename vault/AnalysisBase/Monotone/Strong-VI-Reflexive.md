---
type: "theorem"
title: "Strong variational inequality on a reflexive space"
summary: "A monotone, coercive, hemicontinuous operator on a closed convex set has a strong solution."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_strong_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VariationalInequality"
task: "MONOTONE-VI-STRONG"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a reflexive real normed space, and let $K \subseteq X$ be closed and convex. If $A : X \to X'$ is [[Monotone-Operator|monotone]], [[Coercive-Operator|coercive]] and [[Hemicontinuous-Operator|hemicontinuous]] on $K$, then there is $u \in K$ with $\langle A u, v - u \rangle \ge 0$ for all $v \in K$.

## Why it matters

It's the classical Browder–Minty form of the existence theorem, as in standard treatments of variational inequalities.

## Proof idea

Combine [[Weak-VI-Reflexive]] with [[Minty-Lemma]], since a closed set contains its closure.

## Fidelity

It's a direct corollary, stated separately because it's the form most often used. The source paper combines the theorem and remark in the text rather than stating this as a theorem.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VariationalInequality`

**Lean:** `AnalysisBase.Monotone.exists_strong_vi`, in `AnalysisBase.Monotone.VariationalInequality`

```lean
AnalysisBase.Monotone.exists_strong_vi.{u_1} {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)) {K : Set X} (hK : Convex ℝ K)
  (hK_closed : IsClosed K) {A : X → StrongDual ℝ X}
  (hmono : AnalysisBase.Monotone.IsMonotoneOperator K A)
  (hcoer : AnalysisBase.Monotone.IsCoerciveOperator K A)
  (hhemi : AnalysisBase.Monotone.IsHemicontinuousOperator K A) : ∃ u ∈ K, ∀ v ∈ K, 0 ≤ (A u) (v - u)
```

**Proof record:** [[Strong-VI-Reflexive.proof]]

## Lean dependencies

- [[Coercive-Operator]]
- [[Hemicontinuous-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
