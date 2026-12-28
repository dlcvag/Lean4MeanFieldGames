---
type: "theorem"
title: "Minty's lemma"
summary: "For a hemicontinuous operator, a weak solution in the set is a strong solution."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.strong_vi_of_weak_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VariationalInequality"
task: "MONOTONE-VI-MINTY"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, let $K \subseteq X$ be convex, and let $A : X \to X'$ be [[Hemicontinuous-Operator|hemicontinuous]] on $K$. If $u \in K$ satisfies $\langle A v, v - u \rangle \ge 0$ for all $v \in K$, then $\langle A u, v - u \rangle \ge 0$ for all $v \in K$.

## Why it matters

It recovers an equation or strong inequality from the weak formulation.

## Proof idea

Test with $u + t(v - u)$, divide by $t > 0$, and let $t \to 0^+$ using hemicontinuity.

## Fidelity

This is Ferreira, Gomes and Üçer (2025), Remark `rmk:hemicontinuous-upgrade`. Monotonicity isn't needed for this direction. $u$ must lie in $K$, not just in its closure. That is why the combined existence result assumes $K$ is closed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VariationalInequality`

**Lean:** `AnalysisBase.Monotone.strong_vi_of_weak_vi`, in `AnalysisBase.Monotone.VariationalInequality`

```lean
AnalysisBase.Monotone.strong_vi_of_weak_vi.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {K : Set X} (hK : Convex ℝ K) {A : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsHemicontinuousOperator K A) {u : X} (hu : u ∈ K)
  (hweak : ∀ v ∈ K, 0 ≤ (A v) (v - u)) (v : X) : v ∈ K → 0 ≤ (A u) (v - u)
```

**Proof record:** [[Minty-Lemma.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
<!-- generated:end -->
