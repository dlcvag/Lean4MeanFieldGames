---
type: "theorem"
title: "Maximum principle for h'' at least mu^2 h on an interval"
summary: "A function with h'' at least mu^2 h on (0,T) that is nonpositive at both endpoints is nonpositive on [0,T]."
tags: ["analysis", "ode", "maximum-principle", "project-lemma"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.max_principle_ode"]
challenge: "Challenges.AnalysisBase.TimeSpaces.SinhComparison"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $T>0$ and $\mu>0$. Let $h:\mathbb R\to\mathbb R$ be continuous on $[0,T]$, differentiable on $(0,T)$ with $h'$ differentiable on $(0,T)$, with $h(0)\le0$, $h(T)\le0$ and $\mu^2h(t)\le h''(t)$ for all $t\in(0,T)$. Here $h'$ and $h''$ denote the first and second derivatives of $h$. Then $h(t)\le0$ for all $t\in[0,T]$.

## Why it matters

It is the comparison principle behind the $\sinh$ interpolation bound [[Sinh-Turnpike-Bound]], and so behind exponential decay estimates away from the endpoints of a time interval.

## Proof idea

If $h$ were positive somewhere, its maximum on the compact interval would be attained at an interior point $t^*$ with $h(t^*)>0$. There $h'(t^*)=0$, so $h''(t^*)\le0$ (otherwise $h'>0$ just to the right of $t^*$ and the mean value theorem makes $h$ larger than $h(t^*)$ there). This contradicts $h''(t^*)\ge\mu^2h(t^*)>0$.

## Fidelity

All hypotheses are those printed above; no regularity is assumed at the endpoints beyond continuity. No printed source states it in this form, so this is a project lemma, adapted from a private formalization of a paper by the author.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.SinhComparison`

**Lean:** `AnalysisBase.TimeSpaces.max_principle_ode`, in `AnalysisBase.TimeSpaces.SinhComparison`

```lean
AnalysisBase.TimeSpaces.max_principle_ode {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {h : ℝ → ℝ}
  (h_cont : ContinuousOn h (Set.Icc 0 T)) (h_diff1 : DifferentiableOn ℝ h (Set.Ioo 0 T))
  (h_diff2 : DifferentiableOn ℝ (deriv h) (Set.Ioo 0 T)) (h0 : h 0 ≤ 0) (hT_bd : h T ≤ 0)
  (hineq : ∀ t ∈ Set.Ioo 0 T, μ ^ 2 * h t ≤ deriv (deriv h) t) (t : ℝ) : t ∈ Set.Icc 0 T → h t ≤ 0
```

**Proof record:** [[Max-Principle-Second-Order-Comparison.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
