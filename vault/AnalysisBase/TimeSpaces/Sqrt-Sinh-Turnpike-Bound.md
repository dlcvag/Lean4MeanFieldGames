---
type: "theorem"
title: "Sinh turnpike bound for the square root of a supersolution"
summary: "If u is nonnegative with (u')^2 at most 4uw and u'' at least 2(w+mu^2 u), then sqrt(u) satisfies the sinh interpolation bound."
tags: ["analysis", "ode", "turnpike", "project-lemma"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.sqrt_sinh_turnpike_bound"]
challenge: "Challenges.AnalysisBase.TimeSpaces.SinhComparison"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $T>0$, $\mu>0$, let $I\subseteq\mathbb R$ be open with $[0,T]\subseteq I$, and let $u:\mathbb R\to\mathbb R$ be of class $C^2$ on $I$. Let $w:\mathbb R\to\mathbb R$. Assume that on $[0,T]$: $u\ge0$, $w\ge0$, $(u')^2\le4uw$ and $u''\ge2(w+\mu^2u)$, where $u'$ and $u''$ denote the first and second derivatives of $u$. Then for $t\in[0,T]$
$$\sqrt{u(t)}\le\frac{\sinh(\mu(T-t))}{\sinh(\mu T)}\sqrt{u(0)}+\frac{\sinh(\mu t)}{\sinh(\mu T)}\sqrt{u(T)}.$$

## Why it matters

It transfers the interpolation bound [[Sinh-Turnpike-Bound]] to a norm-like quantity $\sqrt u$ that is not itself $C^2$ where $u$ vanishes, as happens for the norm of a vector-valued solution.

## Proof idea

For $\delta>0$ the function $f_\delta=\sqrt{u+\delta^2}$ is $C^2$ near $[0,T]$ and $f_\delta''\ge\mu^2(f_\delta-\delta)$: the bound $(u')^2\le4uw$ gives $f_\delta''\ge\mu^2u/f_\delta$ and $u/f_\delta\ge f_\delta-\delta$. Apply [[Sinh-Turnpike-Bound]] to $f_\delta-\delta$ and let $\delta\to0^+$.

## Fidelity

All hypotheses are those printed above; $w$ is only assumed nonnegative on $[0,T]$ and need not be regular. No printed source states it, so this is a project lemma, adapted from a private formalization of a paper by the author.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.SinhComparison`

**Lean:** `AnalysisBase.TimeSpaces.sqrt_sinh_turnpike_bound`, in `AnalysisBase.TimeSpaces.SinhComparison`

```lean
AnalysisBase.TimeSpaces.sqrt_sinh_turnpike_bound {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {I : Set ℝ}
  (hI : IsOpen I) (hIT : Set.Icc 0 T ⊆ I) {u w : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 2 u I)
  (hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t) (hw_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t)
  (hcs : ∀ t ∈ Set.Icc 0 T, deriv u t ^ 2 ≤ 4 * u t * w t)
  (hode : ∀ t ∈ Set.Icc 0 T, 2 * (w t + μ ^ 2 * u t) ≤ deriv (deriv u) t) (t : ℝ) :
  t ∈ Set.Icc 0 T →
    √(u t) ≤
      Real.sinh (μ * (T - t)) / Real.sinh (μ * T) * √(u 0) +
        Real.sinh (μ * t) / Real.sinh (μ * T) * √(u T)
```

**Proof record:** [[Sqrt-Sinh-Turnpike-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
