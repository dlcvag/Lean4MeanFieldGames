---
type: "theorem"
title: "Weak variational inequality from a strong solution"
summary: "For a monotone operator on a set, every solution in that set of the strong variational inequality also solves the weak one."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.weak_vi_of_strong_vi"]
challenge: "Challenges.AnalysisBase.Monotone.VanishingRegularization"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, let $X'$ be its continuous dual, let $K \subseteq X$, and let $A : X \to X'$ be [[Monotone-Operator|monotone]] on $K$. If $u \in K$ satisfies $\langle A u, v - u \rangle \ge 0$ for all $v \in K$, then $\langle A v, v - u \rangle \ge 0$ for all $v \in K$.

## Why it matters

It converts a strong variational inequality into Minty's weak formulation, where the operator is evaluated at fixed test vectors $v \in K$ so that weak limits of approximate solutions can be taken directly.

## Proof idea

For any $v \in K$, monotonicity of $A$ on $K$ applied to $v$ and $u \in K$ gives $\langle A v - A u, v - u \rangle \ge 0$; adding $\langle A u, v - u \rangle \ge 0$ yields $\langle A v, v - u \rangle \ge 0$.

## Fidelity

This result is standard (the elementary converse direction to [[Minty-Lemma]]) and new to this project with no single source. Neither convexity nor closedness of $K$ is assumed, and $A$ need not be hemicontinuous; membership $u \in K$ is required so that `IsMonotoneOperator K A` applies to the pair $(v, u)$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.VanishingRegularization`

**Lean:** `AnalysisBase.Monotone.weak_vi_of_strong_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

```lean
AnalysisBase.Monotone.weak_vi_of_strong_vi.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {K : Set X} {A : X → StrongDual ℝ X}
  (hA : AnalysisBase.Monotone.IsMonotoneOperator K A) {u : X} (hu : u ∈ K)
  (hstrong : ∀ v ∈ K, 0 ≤ (A u) (v - u)) (v : X) : v ∈ K → 0 ≤ (A v) (v - u)
```

**Proof record:** [[Weak-VI-Of-Strong-VI.proof]]

## Lean dependencies

- [[Monotone-Operator]]
<!-- generated:end -->
