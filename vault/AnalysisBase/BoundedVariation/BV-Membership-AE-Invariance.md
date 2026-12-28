---
type: "theorem"
title: "BV membership depends only on the a.e. class"
summary: "Functions equal almost everywhere on the domain are either both in BV or both not."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.memBV_congr_ae"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-MEMBERSHIP-AE-INVARIANCE"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$, and let $u,v:\mathbb R^d\to\mathbb R$ agree almost everywhere on $\Omega$ for Lebesgue measure. Then $u\in BV(\Omega)$ if and only if $v\in BV(\Omega)$, in the sense of [[Bounded-Variation]].

## Why it matters

It lets BV membership be checked on any convenient representative.

## Proof idea

Integrability on $\Omega$ is invariant under almost-everywhere equality, and so is the variation by [[BV-Variation-AE-Invariance]].

## Fidelity

Evans–Gariepy, revised edition, Definition 5.1(i), p. 194; an immediate consequence, not a numbered result. Openness is not needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.memBV_congr_ae`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.memBV_congr_ae {d : ℕ} {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  {u v : AnalysisBase.BoundedVariation.E d → ℝ} (huv : u =ᵐ[MeasureTheory.volume.restrict Ω] v) :
  AnalysisBase.BoundedVariation.MemBV Ω u ↔ AnalysisBase.BoundedVariation.MemBV Ω v
```

**Proof record:** [[BV-Membership-AE-Invariance.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
