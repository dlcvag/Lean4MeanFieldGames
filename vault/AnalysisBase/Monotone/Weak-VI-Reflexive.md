---
type: "theorem"
title: "Weak variational inequality on a reflexive space"
summary: "A monotone coercive operator on a convex set has a weak solution in its closure."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_weak_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VariationalInequality"
task: "MONOTONE-VI-WEAK"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $X$ be a reflexive real normed space, and let $K \subseteq X$ be convex. If $A : X \to X'$ is [[Monotone-Operator|monotone]] and [[Coercive-Operator|coercive]] on $K$, then there is $u \in \overline{K}$ with $\langle A v, v - u \rangle \ge 0$ for all $v \in K$.

## Why it matters

It's the abstract existence theorem behind the congestion and weak-growth cases in the stationary and time-dependent papers.

## Proof idea

Each $v \in K$ gives a weakly closed half-space of candidates $u$. Coercivity puts the relevant part in a fixed ball, which is weakly compact by reflexivity. The polytope case gives the finite intersection property.

## Fidelity

This is Ferreira, Gomes and Üçer (2025), Theorem `thm:monotone.abstract-weak`. The paper says nonempty; here nonemptiness follows from coercivity, which needs a point of $K$. Reflexivity is stated as surjectivity of the canonical map into the bidual, since Mathlib has no normed reflexivity predicate. A reflexive normed space is automatically complete, so the paper's Banach hypothesis isn't assumed separately. The solution is in the closure and need not be in $K$, as in the paper. $A$ is total, with conditions only on $K$, which loses nothing.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VariationalInequality`

**Lean:** `AnalysisBase.Monotone.exists_weak_vi`, in `AnalysisBase.Monotone.VariationalInequality`

```lean
AnalysisBase.Monotone.exists_weak_vi.{u_1} {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)) {K : Set X} (hK : Convex ℝ K)
  {A : X → StrongDual ℝ X} (hmono : AnalysisBase.Monotone.IsMonotoneOperator K A)
  (hcoer : AnalysisBase.Monotone.IsCoerciveOperator K A) :
  ∃ u ∈ closure K, ∀ v ∈ K, 0 ≤ (A v) (v - u)
```

**Proof record:** [[Weak-VI-Reflexive.proof]]

## Lean dependencies

- [[Coercive-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
