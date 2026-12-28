---
type: "theorem"
title: "Smooth L1 approximation of BV functions"
summary: "Every BV function on an open set is an L1 limit of BV functions smooth on that set, without control of their variations."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.smooth_l1_approximation"]
challenge: "Challenges.AnalysisBase.BoundedVariation.VariationDensity"
task: "BV-SMOOTH-L1-APPROXIMATION"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $u\in BV(\Omega)$, in the sense of [[Bounded-Variation]]. Then there are functions $v_n:\mathbb R^d\to\mathbb R$ such that, for every $n$, $v_n\in BV(\Omega)$ and $v_n$ is $C^\infty$ on $\Omega$, and
$$
\int_\Omega|v_n-u|\,dx\to0.
$$
Nothing is asserted about the variations $V_\Omega(v_n)$.

## Why it matters

It is the $L^1$ part of [[BV-Smooth-Strict-Approximation]], available while the strict version is open.

## Proof idea

Mathlib's density of smooth compactly supported functions in $L^1(\Omega)$ gives the approximants, as functions on $\mathbb R^d$ whose support need not lie in $\Omega$. Their gradients are integrable, so [[BV-Smooth-Variation-Upper-Bound]] shows they are in $BV(\Omega)$.

## Fidelity

Evans–Gariepy, revised edition, §5.2.2, Theorem 5.3, pp. 199–200, with the convergence of variations omitted deliberately; this is a partial result, not a substitute for [[BV-Smooth-Strict-Approximation]]. Smoothness is of order $C^\infty$, written explicitly as the coercion of $\top:\mathbb N_\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.VariationDensity`

**Lean:** `AnalysisBase.BoundedVariation.smooth_l1_approximation`, in `AnalysisBase.BoundedVariation.VariationDensity`

```lean
AnalysisBase.BoundedVariation.smooth_l1_approximation {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ} (hu : AnalysisBase.BoundedVariation.MemBV Ω u) :
  ∃ v,
    (∀ (n : ℕ), AnalysisBase.BoundedVariation.MemBV Ω (v n) ∧ ContDiffOn ℝ (↑⊤) (v n) Ω) ∧
      Filter.Tendsto (fun n => MeasureTheory.eLpNorm (v n - u) 1 (MeasureTheory.volume.restrict Ω))
        Filter.atTop (nhds 0)
```

**Proof record:** [[BV-Smooth-L1-Approximation.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
