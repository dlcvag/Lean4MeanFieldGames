---
type: "theorem"
title: "Upper bound for the variation of a C1 function"
summary: "The variation of a C1 function on an open set is at most the integral of its gradient norm."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_le_lintegral_fderiv_norm"]
challenge: "Challenges.AnalysisBase.BoundedVariation.VariationDensity"
task: "BV-SMOOTH-VARIATION-UPPER-BOUND"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $u:\mathbb R^d\to\mathbb R$ be $C^1$ on $\Omega$. Then its variation, in the sense of [[Bounded-Variation]], satisfies
$$
V_\Omega(u)\le\int_\Omega|Du(x)|\,dx\quad\text{in }[0,\infty],
$$
where $|Du(x)|$ is the operator norm of the derivative and the integral is the extended nonnegative integral.

## Why it matters

It is one direction of [[BV-Smooth-Variation-Identity]], and shows that smooth functions with integrable gradient on $\Omega$ have finite variation, which [[BV-Smooth-L1-Approximation]] uses.

## Proof idea

For a unit test field $\varphi$, integrate by parts coordinatewise: compact support of $\varphi$ inside $\Omega$ makes every product integrable even if $u$ or $Du$ is not globally integrable. Then $\int u\operatorname{div}\varphi=-\int Du\cdot\varphi\le\int_\Omega|Du|$.

## Fidelity

Evans–Gariepy, revised edition, §5.1, the integration-by-parts estimate in the unnumbered Sobolev example, p. 197. This is only the upper bound; the equality is the separate open target [[BV-Smooth-Variation-Identity]]. The right side may be infinite.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.VariationDensity`

**Lean:** `AnalysisBase.BoundedVariation.variation_le_lintegral_fderiv_norm`, in `AnalysisBase.BoundedVariation.VariationDensity`

```lean
AnalysisBase.BoundedVariation.variation_le_lintegral_fderiv_norm {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
  AnalysisBase.BoundedVariation.variation Ω u ≤
    ∫⁻ (x : AnalysisBase.BoundedVariation.E d) in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖
```

**Proof record:** [[BV-Smooth-Variation-Upper-Bound.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
