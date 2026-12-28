---
type: "theorem"
title: "Sinh interpolation (turnpike) bound for V'' at least mu^2 V"
summary: "If V'' is at least mu^2 V on (0,T), then V lies below the sinh interpolant of its endpoint values, whose kernels decay exponentially."
tags: ["analysis", "ode", "turnpike", "project-lemma"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.sinh_turnpike_bound", "AnalysisBase.TimeSpaces.sinh_ratio_le_exp_left", "AnalysisBase.TimeSpaces.sinh_ratio_le_exp_right"]
challenge: "Challenges.AnalysisBase.TimeSpaces.SinhComparison"
task: "INTERVAL-SINH-COMPARISON"
sources: []
authored_by: ["claude"]
---

## Statement

Let $T>0$ and $\mu>0$, and let $V$ be continuous on $[0,T]$, differentiable on $(0,T)$ with $V'$ differentiable on $(0,T)$, and $\mu^2V(t)\le V''(t)$ for all $t\in(0,T)$, where $V'$ and $V''$ denote the first and second derivatives of $V$. Then for all $t\in[0,T]$
$$V(t)\le\frac{\sinh(\mu(T-t))}{\sinh(\mu T)}V(0)+\frac{\sinh(\mu t)}{\sinh(\mu T)}V(T).$$
Moreover, for $t\in[0,T]$,
$$\frac{\sinh(\mu(T-t))}{\sinh(\mu T)}\le e^{-\mu t},\qquad\frac{\sinh(\mu t)}{\sinh(\mu T)}\le e^{-\mu(T-t)}.$$

## Why it matters

Away from the endpoints the bound decays exponentially in the distance to the endpoints, which is the turnpike phenomenon for second-order equations of mean field games. The same bound for the square root of a function with a weaker structure is [[Sqrt-Sinh-Turnpike-Bound]].

## Proof idea

Let $B$ be the $\sinh$ combination with $B(0)=V(0)$, $B(T)=V(T)$ and $B''=\mu^2B$. Apply the maximum principle [[Max-Principle-Second-Order-Comparison]] to $V-B$. The kernel bounds follow from $\sinh(a-b)\le e^{-b}\sinh a$ for $b\ge0$.

## Fidelity

All hypotheses are those printed above. No printed source states it in this form, so this is a project lemma, adapted from a private formalization of a paper by the author. The kernel bounds are proved without the factor $1/(1-e^{-2\mu T})$, which an earlier cruder form carried.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.SinhComparison`

**Lean:** `AnalysisBase.TimeSpaces.sinh_turnpike_bound`, in `AnalysisBase.TimeSpaces.SinhComparison`

```lean
AnalysisBase.TimeSpaces.sinh_turnpike_bound {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {V : ℝ → ℝ}
  (hV_cont : ContinuousOn V (Set.Icc 0 T)) (hV_diff1 : DifferentiableOn ℝ V (Set.Ioo 0 T))
  (hV_diff2 : DifferentiableOn ℝ (deriv V) (Set.Ioo 0 T))
  (hineq : ∀ t ∈ Set.Ioo 0 T, μ ^ 2 * V t ≤ deriv (deriv V) t) (t : ℝ) :
  t ∈ Set.Icc 0 T →
    V t ≤
      Real.sinh (μ * (T - t)) / Real.sinh (μ * T) * V 0 +
        Real.sinh (μ * t) / Real.sinh (μ * T) * V T
```

**Proof record:** [[Sinh-Turnpike-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
