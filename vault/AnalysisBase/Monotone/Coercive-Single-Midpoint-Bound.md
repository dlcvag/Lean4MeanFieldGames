---
type: "theorem"
title: "Radius bound from the variational inequality at one midpoint"
summary: "For a coercive operator, the variational inequality tested only at the midpoint of u and the base point bounds u."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_single_midpoint"]
challenge: "Challenges.AnalysisBase.Monotone.CoerciveBound"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $A : X\to X'$ be [[Coercive-Operator|coercive]] on $K$ with base point $v_0\in K$. Then there is $R$ such that every $u$ whose midpoint $m=(u+v_0)/2$ lies in $K$ and satisfies $\langle Am, m-u\rangle\ge 0$ has $\|u\|\le R$.

## Why it matters

This is the form of the bound the existence proof for weak variational inequalities uses ([[Exists-Strong-VI-Of-Regularized-Strong-VI]] and the Debrunner-Flor step): the inequality is only known at finitely many test points, among them the midpoint. The library had it as a private lemma of the variational-inequality module.

## Proof idea

Since $m-u=-(m-v_0)$, the hypothesis gives $\langle Am,m-v_0\rangle\le 0$, so $\langle Am-Av_0,m-v_0\rangle\le\|Av_0\|\,\|m-v_0\|$. Coercivity forces $\|m\|\le \max(R_0,\|Av_0\|\|v_0\|)$ and $u=2m-v_0$.

## Fidelity

The base point is existentially quantified, as the definition of coercivity supplies it; no convexity is assumed since membership of $m$ in $K$ is a hypothesis. A project lemma; its Lean proof is the one adapted from the paper formalization (FerreiraGomesUcer2025) and already used privately in the library.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.CoerciveBound`

**Lean:** `AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_single_midpoint`, in `AnalysisBase.Monotone.CoerciveBound`

```lean
AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_single_midpoint.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} {A : X → StrongDual ℝ X}
  (h : AnalysisBase.Monotone.IsCoerciveOperator K A) :
  ∃ v₀ ∈ K,
    ∃ R,
      ∀ (u : X),
        (1 / 2) • u + (1 / 2) • v₀ ∈ K →
          0 ≤ (A ((1 / 2) • u + (1 / 2) • v₀)) ((1 / 2) • u + (1 / 2) • v₀ - u) → ‖u‖ ≤ R
```

**Proof record:** [[Coercive-Single-Midpoint-Bound.proof]]

## Lean dependencies

- [[Coercive-Operator]]
<!-- generated:end -->
