---
type: "theorem"
title: "Uniqueness for strictly monotone variational inequalities"
summary: "If A is strictly monotone on K, the strong variational inequality on K has at most one solution."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.vi_unique_of_strictlyMonotone"]
challenge: "Challenges.AnalysisBase.Monotone.StrictUniqueness"
task: "VI-STRICT-UNIQUENESS"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $X$ be a real normed space, $K \subseteq X$, and $A : X \to X'$ strictly monotone on $K$: $\langle Au - Av, u - v\rangle > 0$ for all $u \ne v$ in $K$. If $u_1, u_2 \in K$ both satisfy $\langle Au_i, v - u_i\rangle \ge 0$ for every $v \in K$, then $u_1 = u_2$.

## Why it matters

Together with existence ([[Strong-VI-Reflexive]]) it gives unique solvability of variational inequalities for strictly monotone operators; [[Strictly-Monotone-Injective]] is the case $K = X$ for equations.

## Proof idea

Test the inequality for $u_1$ with $v = u_2$ and the one for $u_2$ with $v = u_1$ and add: $\langle Au_1 - Au_2, u_1 - u_2\rangle \le 0$, which strict monotonicity forbids unless $u_1 = u_2$.

## Fidelity

Strict monotonicity is an inline hypothesis, as in [[Strictly-Monotone-Injective]], rather than a new specification definition. $K$ need not be convex or closed. No printed source states this result: it is a project lemma (section 7 of `plan.md`), and the panel's agreement is the evidence that it is the statement wanted. Its Lean proof was adapted from an unpublished formalization, which is not cited as a source for the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.StrictUniqueness`

**Lean:** `AnalysisBase.Monotone.vi_unique_of_strictlyMonotone`, in `AnalysisBase.Monotone.StrictUniqueness`

```lean
AnalysisBase.Monotone.vi_unique_of_strictlyMonotone.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {K : Set X} {A : X → StrongDual ℝ X}
  (hStrict : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → 0 < (A u - A v) (u - v)) {u₁ u₂ : X} (hu₁ : u₁ ∈ K)
  (hu₂ : u₂ ∈ K) (h₁ : ∀ v ∈ K, 0 ≤ (A u₁) (v - u₁)) (h₂ : ∀ v ∈ K, 0 ≤ (A u₂) (v - u₂)) : u₁ = u₂
```

**Proof record:** [[VI-Unique-Of-Strictly-Monotone.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
