---
type: "theorem"
title: "Second derivative of a power of a positive function"
summary: "For a positive C^2 function F, (F^a)'' = a F^(a-2) (F F'' + (a-1) F'^2)."
tags: ["analysis", "convexity", "calculus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.deriv2_rpow_eq"]
challenge: "Challenges.AnalysisBase.Convex.PowerLogCriteria"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open, $F:\mathbb R\to\mathbb R$ of class $C^2$ on $I$ with $F>0$ on $I$, and $a\in\mathbb R$. Then for every $t\in I$,
$$(F^a)''(t)=a\,F(t)^{a-2}\bigl(F(t)F''(t)+(a-1)F'(t)^2\bigr).$$
Derivatives are ordinary derivatives, and $F^a$ is the real power.

## Why it matters

It reduces the convexity or concavity of $F^a$ to the sign of $FF''+(a-1)F'^2$; see [[Power-Convexity-Criterion]].

## Proof idea

On a neighbourhood of $t$ one has $(F^a)'=aF^{a-1}F'$; differentiate this product once more and use $F^{a-1}=F\cdot F^{a-2}$.

## Fidelity

No printed source states this identity; it is a project lemma, an elementary computation. The hypotheses (openness of $I$, $C^2$ on $I$, positivity on $I$) are exactly those of the Lean statement, and positivity is what makes the real power differentiable for every $a$. The statement is not vacuous: $F\equiv1$ gives $0=0$, and $F(t)=t$ on $I=(1,2)$, $a=2$ gives $2=2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerLogCriteria`

**Lean:** `AnalysisBase.Convex.deriv2_rpow_eq`, in `AnalysisBase.Convex.PowerLogCriteria`

```lean
AnalysisBase.Convex.deriv2_rpow_eq {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ}
  (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t) (a t : ℝ) :
  t ∈ I →
    deriv (deriv fun τ => F τ ^ a) t =
      a * F t ^ (a - 2) * (F t * deriv (deriv F) t + (a - 1) * deriv F t ^ 2)
```

**Proof record:** [[Second-Derivative-Of-Rpow.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
