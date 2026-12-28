---
type: "theorem"
title: "Strict smooth approximation of BV functions"
summary: "Every BV function on an open set is the L1 limit of BV functions smooth on that set whose variations converge to its variation."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.smooth_strict_approximation"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SmoothVariation"
task: "BV-SMOOTH-STRICT-APPROXIMATION"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $u\in BV(\Omega)$, in the sense of [[Bounded-Variation]]. Then there are functions $v_n:\mathbb R^d\to\mathbb R$ such that, for every $n$, $v_n\in BV(\Omega)$ and $v_n$ is $C^\infty$ on $\Omega$, and
$$
\int_\Omega|v_n-u|\,dx\to0,\qquad V_\Omega(v_n)\to V_\Omega(u).
$$
There is no boundary condition, no requirement of compact support, and no claim that $V_\Omega(v_n-u)\to0$.

## Why it matters

Strict approximation transfers identities and inequalities proved for smooth functions to BV functions, for example chain rules, traces and lower semicontinuity of convex functionals of the derivative.

## Proof idea

Use a locally finite partition of unity subordinate to an exhaustion of $\Omega$, mollify each localized piece at a scale small enough that the $L^1$ errors and the commutator terms from the cutoffs are summable, and sum. [[BV-Variation-Lower-Semicontinuity]] gives the lower bound on the variations; the construction gives the upper bound. [[BV-Smooth-L1-Approximation]] is the $L^1$ part only.

## Fidelity

Evans–Gariepy, revised edition, §5.2.2, Theorem 5.3, statement pp. 199–200, proof pp. 200–202. Smoothness is on $\Omega$ only, of order $C^\infty$ written explicitly as the coercion of $\top:\mathbb N_\infty$, since bare $\top$ would mean analytic at this Mathlib pin. Requiring compact support in $\Omega$ would be false: for $u=1$ on $(0,1)$, $V(u)=0$ but any smooth compactly supported $v$ has $V(v)\ge2\int|v|$. Not proved by BV-B1; open.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SmoothVariation`

**Lean:** `AnalysisBase.BoundedVariation.smooth_strict_approximation`, in `AnalysisBase.BoundedVariation.SmoothVariation`

```lean
AnalysisBase.BoundedVariation.smooth_strict_approximation {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ} (hu : AnalysisBase.BoundedVariation.MemBV Ω u) :
  ∃ v,
    (∀ (n : ℕ), AnalysisBase.BoundedVariation.MemBV Ω (v n) ∧ ContDiffOn ℝ (↑⊤) (v n) Ω) ∧
      Filter.Tendsto (fun n => MeasureTheory.eLpNorm (v n - u) 1 (MeasureTheory.volume.restrict Ω))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => AnalysisBase.BoundedVariation.variation Ω (v n)) Filter.atTop
          (nhds (AnalysisBase.BoundedVariation.variation Ω u))
```

**Proof record:** [[BV-Smooth-Strict-Approximation.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
