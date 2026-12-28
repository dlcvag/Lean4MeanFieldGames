---
type: "theorem"
title: "Convexity or concavity of a power from a differential inequality"
summary: "If F > 0 is C^2 and F F'' + (a-1) F'^2 >= 0 on (0,T), then F^a is convex on [0,T] for a >= 0 and concave for a <= 0."
tags: ["analysis", "convexity", "calculus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.convexOn_rpow_of_mul_deriv2_ge", "AnalysisBase.Convex.concaveOn_rpow_of_mul_deriv2_ge"]
challenge: "Challenges.AnalysisBase.Convex.PowerLogCriteria"
task: "CONVEX-POWER-LOG-CRITERIA"
sources: []
authored_by: ["claude"]
---

## Statement

Let $T\ge0$, $I\subseteq\mathbb R$ open with $[0,T]\subseteq I$, and $F:\mathbb R\to\mathbb R$ of class $C^2$ on $I$ with $F>0$ on $I$. Suppose
$$F(t)F''(t)+(a-1)F'(t)^2\ge0\quad\text{for all }t\in(0,T).$$
If $a\ge0$, then $t\mapsto F(t)^a$ is convex on $[0,T]$; if $a\le0$, it is concave on $[0,T]$. The second derivative is that of [[Second-Derivative-Of-Rpow]].

## Why it matters

It is the standard test for convexity or concavity of powers of a solution of a differential equation, such as a density along a flow.

## Proof idea

By [[Second-Derivative-Of-Rpow]], $(F^a)''=aF^{a-2}(FF''+(a-1)F'^2)$, whose sign is that of $a$ times the bracket. Mathlib's second-derivative test for convexity (`convexOn_of_deriv2_nonneg`, `concaveOn_of_deriv2_nonpos`) concludes on $[0,T]$ by continuity at the endpoints.

## Fidelity

No printed source states it in this form; a project lemma, taken from a private formalization. The function is positive and $C^2$ on an open set $I$ around the whole interval, so continuity at $0$ and $T$ is automatic; the inequality is assumed only on the open interval $(0,T)$. Every real $a$ is covered: $a\ge0$ by the convexity statement and $a\le0$ by the concavity statement. At $a=0$ both hold, trivially, since $F^0\equiv1$. The statement is not vacuous: $F(t)=1+t$, $a=2$ satisfies the inequality and $F^2$ is convex.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerLogCriteria`

**Lean:** `AnalysisBase.Convex.convexOn_rpow_of_mul_deriv2_ge`, in `AnalysisBase.Convex.PowerLogCriteria`

```lean
AnalysisBase.Convex.convexOn_rpow_of_mul_deriv2_ge {T a : ℝ} (_hT : 0 ≤ T) (ha : 0 ≤ a) {I : Set ℝ}
  (hI : IsOpen I) (hIT : Set.Icc 0 T ⊆ I) {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I)
  (hF_pos : ∀ t ∈ I, 0 < F t)
  (hineq : ∀ t ∈ Set.Ioo 0 T, 0 ≤ F t * deriv (deriv F) t + (a - 1) * deriv F t ^ 2) :
  ConvexOn ℝ (Set.Icc 0 T) fun t => F t ^ a
```

**Proof record:** [[Power-Convexity-Criterion.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
