---
type: "theorem"
title: "A finite derivative measure gives BV"
summary: "An integrable function whose weak gradient is a finite vector measure belongs to BV."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.memBV_of_hasBVGradient"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-MEMBERSHIP-OF-FINITE-DERIVATIVE"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$, and let $u:\mathbb R^d\to\mathbb R$. If a vector measure $D$ represents the weak gradient of $u$ on $\Omega$, in the sense of [[BV-Derivative]], then $u\in BV(\Omega)$, in the sense of [[Bounded-Variation]].

## Why it matters

It is the reverse implication of [[BV-Finite-Derivative-Representation]], stated separately without openness.

## Proof idea

Integrability is part of the derivative relation, and finiteness of $V_\Omega(u)$ follows from [[BV-Variation-Bounded-By-Derivative-Mass]] and finiteness of $\lvert D\rvert$.

## Fidelity

Evans–Gariepy, revised edition, Definition 5.1(i), p. 194, and §5.1 Remark (ii), p. 197. Openness is not assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.memBV_of_hasBVGradient`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.memBV_of_hasBVGradient {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} {u : AnalysisBase.BoundedVariation.E d → ℝ}
  {D :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)}
  (hD : AnalysisBase.BoundedVariation.HasBVGradient Ω u D) : AnalysisBase.BoundedVariation.MemBV Ω u
```

**Proof record:** [[BV-Membership-Of-Finite-Derivative.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
