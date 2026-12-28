---
type: "theorem"
title: "Variation depends only on the a.e. class"
summary: "Functions equal almost everywhere on the domain have the same test-field variation."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.variation_congr_ae"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-VARIATION-AE-INVARIANCE"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$, and let $u,v:\mathbb R^d\to\mathbb R$ agree almost everywhere on $\Omega$ for Lebesgue measure. Then $V_\Omega(u)=V_\Omega(v)$ in $[0,\infty]$, with $V_\Omega$ the variation of [[Bounded-Variation]].

## Why it matters

It makes the variation a function of the Lebesgue class, so BV notions are insensitive to the choice of representative.

## Proof idea

Each pairing $\int_\Omega u\operatorname{div}\varphi$ is unchanged under almost-everywhere equality on $\Omega$.

## Fidelity

Immediate from Evans–Gariepy, revised edition, Definition 5.1(i), p. 194; not a numbered result. Openness is not needed. It says nothing about pointwise variation of representatives.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.variation_congr_ae`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.variation_congr_ae {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} {u v : AnalysisBase.BoundedVariation.E d → ℝ}
  (huv : u =ᵐ[MeasureTheory.volume.restrict Ω] v) :
  AnalysisBase.BoundedVariation.variation Ω u = AnalysisBase.BoundedVariation.variation Ω v
```

**Proof record:** [[BV-Variation-AE-Invariance.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
