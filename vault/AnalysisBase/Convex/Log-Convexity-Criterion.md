---
type: "theorem"
title: "Log-convexity of a positive function from a differential inequality"
summary: "If F > 0 is C^2 and F'^2 <= F F'' on (0,T), then log F is convex on [0,T]."
tags: ["analysis", "convexity", "calculus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.convexOn_log_of_mul_deriv2_ge"]
challenge: "Challenges.AnalysisBase.Convex.PowerLogCriteria"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $T\ge0$, $I\subseteq\mathbb R$ open with $[0,T]\subseteq I$, and $F:\mathbb R\to\mathbb R$ of class $C^2$ on $I$ with $F>0$ on $I$. If $F'(t)^2\le F(t)F''(t)$ for all $t\in(0,T)$, then $t\mapsto\log F(t)$ is convex on $[0,T]$. This is the borderline companion of [[Power-Convexity-Criterion]].

## Why it matters

Log-convexity is the borderline case of the power criterion and is preserved by products, so it is the natural hypothesis for densities.

## Proof idea

Near each $t$, $(\log F)'=F'/F$, so $(\log F)''=(FF''-F'^2)/F^2\ge0$, and the second-derivative test applies.

## Fidelity

No printed source states it in this form; a project lemma, taken from a private formalization. Hypotheses are as in [[Power-Convexity-Criterion]]. Since $F>0$ on $I$, `Real.log` is the genuine logarithm, with no junk values. The statement is not vacuous: $F(t)=e^t$ gives equality.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerLogCriteria`

**Lean:** `AnalysisBase.Convex.convexOn_log_of_mul_deriv2_ge`, in `AnalysisBase.Convex.PowerLogCriteria`

```lean
AnalysisBase.Convex.convexOn_log_of_mul_deriv2_ge {T : ℝ} (_hT : 0 ≤ T) {I : Set ℝ} (hI : IsOpen I)
  (hIT : Set.Icc 0 T ⊆ I) {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t)
  (hineq : ∀ t ∈ Set.Ioo 0 T, deriv F t ^ 2 ≤ F t * deriv (deriv F) t) :
  ConvexOn ℝ (Set.Icc 0 T) fun t => Real.log (F t)
```

**Proof record:** [[Log-Convexity-Criterion.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
