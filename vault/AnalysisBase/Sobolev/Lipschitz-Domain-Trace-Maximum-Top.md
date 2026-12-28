---
type: "theorem"
title: "The trace is bounded by the essential supremum at $p=\\infty$"
summary: "On a bounded Lipschitz domain, if u ∈ W^{1,∞}(Ω) and u ≤ m almost everywhere in Ω, then Tu ≤ m almost everywhere on ∂Ω."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "maximum-principle", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.IsBoundaryTrace.ae_le_of_ae_le_top"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["KiSt00"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary ([[Lipschitz-Boundary]]), $T$ a trace
operator on $W^{1,\infty}(\Omega)$ ([[Boundary-Trace-Definitions]],
[[Lipschitz-Domain-Trace-Top]]), $u\in W^{1,\infty}(\Omega)$ and
$m\in\mathbb R$. If $u\le m$ almost everywhere in $\Omega$, then $Tu\le m$ almost everywhere on
$\partial\Omega$ for the surface measure.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

This is the endpoint $p=\infty$ of [[Lipschitz-Domain-Trace-Maximum]].

## Proof idea

Let $f$ be the Lipschitz representative of $u$ ([[Lipschitz-Domain-Trace-Top]]). If $f(z)>m$ at a
point $z\in\overline\Omega$, then $f>m$ on a ball around $z$, which meets $\Omega$ in a nonempty open
set of positive measure, against $u\le m$ almost everywhere. So $f\le m$ on $\overline\Omega$, and
$Tu=f$ on $\partial\Omega$.

## Fidelity

No source prints this statement: it is a consequence proved here, and carries the tag
`project-lemma`. Kinderlehrer and Stampacchia's §5, cited in [[Lipschitz-Domain-Trace-Maximum]], uses
the boundary supremum in their own sense and does not state this inequality. At $p=\infty$ the proof
by vertical averages is replaced by the continuous representative, so the endpoint is a separate
result. The statement uses a level $m$ rather than `essSup`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.IsBoundaryTrace.ae_le_of_ae_le_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.IsBoundaryTrace.ae_le_of_ae_le_top {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω)
  {T :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω ⊤) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ ⊤ (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hT : AnalysisBase.Sobolev.IsBoundaryTrace Ω ⊤ T)
  (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω ⊤)) {m : ℝ}
  (hu :
    ∀ᵐ (z : AnalysisBase.Domains.Ambient (n + 1)) ∂MeasureTheory.volume.restrict ↑Ω,
      ↑↑(TauCeti.W1p.value u) z ≤ m) :
  ∀ᵐ (z : AnalysisBase.Domains.Ambient (n + 1)) ∂AnalysisBase.Sobolev.boundaryMeasure ↑Ω,
    ↑↑(T u) z ≤ m
```

**Proof record:** [[Lipschitz-Domain-Trace-Maximum-Top.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
