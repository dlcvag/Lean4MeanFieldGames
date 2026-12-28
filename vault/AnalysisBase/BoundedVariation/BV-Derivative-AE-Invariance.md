---
type: "theorem"
title: "The BV derivative depends only on the a.e. class"
summary: "A vector measure represents the weak gradient of a function exactly when it represents that of any a.e.-equal function."
tags: ["analysis", "bounded-variation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.hasBVGradient_congr_ae"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-DERIVATIVE-AE-INVARIANCE"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$, let $u,v:\mathbb R^d\to\mathbb R$ agree almost everywhere on $\Omega$ for Lebesgue measure, and let $D$ be a vector measure on $\mathbb R^d$ with values in $\mathbb R^d$. Then $D$ represents the weak gradient of $u$ on $\Omega$, in the sense of [[BV-Derivative]], the derivative of a function of [[Bounded-Variation|bounded variation]], if and only if it represents that of $v$.

## Why it matters

With [[BV-Derivative-Uniqueness]], it makes the derivative measure a function of the Lebesgue class.

## Proof idea

Integrability of $u$ and of each product $u\,\partial_i\varphi$, and each integral, are unchanged under almost-everywhere equality on $\Omega$; the conditions on $D$ do not involve $u$.

## Fidelity

Adapted consequence of Evans–Gariepy, revised edition, Theorem 5.1(ii), p. 195, and the notation of p. 196. Openness is not needed. All integrability clauses are retained.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.hasBVGradient_congr_ae`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.hasBVGradient_congr_ae {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} {u v : AnalysisBase.BoundedVariation.E d → ℝ}
  {D :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)}
  (huv : u =ᵐ[MeasureTheory.volume.restrict Ω] v) :
  AnalysisBase.BoundedVariation.HasBVGradient Ω u D ↔
    AnalysisBase.BoundedVariation.HasBVGradient Ω v D
```

**Proof record:** [[BV-Derivative-AE-Invariance.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
