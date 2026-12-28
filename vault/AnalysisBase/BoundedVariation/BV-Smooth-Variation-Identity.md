---
type: "theorem"
title: "The variation of a C1 function"
summary: "The variation of a C1 function on an open set equals the integral of its gradient norm, both possibly infinite."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_eq_lintegral_fderiv"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SmoothVariation"
task: "BV-SMOOTH-VARIATION-IDENTITY"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $u:\mathbb R^d\to\mathbb R$ be $C^1$ on $\Omega$. Then its variation, in the sense of [[Bounded-Variation]], is
$$
V_\Omega(u)=\int_\Omega|Du(x)|\,dx\quad\text{in }[0,\infty],
$$
where $|Du(x)|$ is the operator norm of the derivative, which equals the Euclidean norm of the gradient, and the integral is the extended nonnegative integral. Both sides may be infinite.

## Why it matters

It identifies the abstract variation with the familiar total variation of a smooth function, and so ties $BV$ to $W^{1,1}$.

## Proof idea

The upper bound is [[BV-Smooth-Variation-Upper-Bound]]. For the lower bound, approximate the unit field $Du/|Du|$ on compact subsets of $\{Du\neq0\}$ by compactly supported $C^1$ fields bounded by one, integrate by parts, and exhaust $\Omega$ to allow infinite total mass.

## Fidelity

Evans–Gariepy, revised edition, §5.1, unnumbered Sobolev example, pp. 197–198, especially the identity of the variation measure with the gradient-norm density on p. 198; this is its $C^1$ specialization in extended-integral form on $\Omega$. The extended integral avoids the zero value of a non-integrable Bochner integral. Not proved by BV-B1; open.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SmoothVariation`

**Lean:** `AnalysisBase.BoundedVariation.variation_eq_lintegral_fderiv`, in `AnalysisBase.BoundedVariation.SmoothVariation`

```lean
AnalysisBase.BoundedVariation.variation_eq_lintegral_fderiv {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
  AnalysisBase.BoundedVariation.variation Ω u =
    ∫⁻ (x : AnalysisBase.BoundedVariation.E d) in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖
```

**Proof record:** [[BV-Smooth-Variation-Identity.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
