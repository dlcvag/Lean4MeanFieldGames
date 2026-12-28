---
type: "theorem"
title: "The trace of a Lipschitz function of a Sobolev function at $p=\\infty$"
summary: "On a bounded Lipschitz domain, if u, v ∈ W^{1,∞}(Ω) and v = θ ∘ u with θ Lipschitz, then Tv = θ ∘ Tu; in particular T((u − k)⁺) = (Tu − k)⁺."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "truncation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.IsBoundaryTrace.comp_ae_eq_top", "AnalysisBase.Sobolev.IsBoundaryTrace.posPart_sub_ae_eq_top"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["KiSt00"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary ([[Lipschitz-Boundary]]), $T$ a trace
operator on $W^{1,\infty}(\Omega)$ ([[Boundary-Trace-Definitions]],
[[Lipschitz-Domain-Trace-Top]]) and
$\theta:\mathbb R\to\mathbb R$ Lipschitz. If $u,v\in W^{1,\infty}(\Omega)$ and $v=\theta\circ u$
almost everywhere in $\Omega$, then $Tv=\theta\circ Tu$ almost everywhere on $\partial\Omega$. In
particular $T\big((u-k)^+\big)=(Tu-k)^+$ for every $k\in\mathbb R$; that $(u-k)^+$ lies in
$W^{1,\infty}(\Omega)$ is part of [[Lipschitz-Domain-Trace-Composition]].

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

This is the endpoint $p=\infty$ of [[Lipschitz-Domain-Trace-Composition]].

## Proof idea

Let $f$ be the Lipschitz representative of $u$ ([[Lipschitz-Domain-Trace-Top]]). Then $\theta\circ f$
is continuous and equals $v$ almost everywhere in $\Omega$, so $Tv=\theta\circ f$ and $Tu=f$ on
$\partial\Omega$ by the defining property of a trace operator.

## Fidelity

No source prints this statement: it is a consequence proved here, and carries the tag
`project-lemma`. Kinderlehrer and Stampacchia (SIAM, 2000), Chapter II, Appendix A, Theorem A.1
(p. 50), treat composition inside $\Omega$ for $1\le s\le\infty$, as cited in
[[Lipschitz-Domain-Trace-Composition]]. At $p=\infty$ the proof by vertical averages is replaced by
the continuous representative, so the endpoint is a separate result. As there, the membership
$\theta\circ u\in W^{1,\infty}(\Omega)$ for a general Lipschitz $\theta$ is a hypothesis.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.IsBoundaryTrace.comp_ae_eq_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.IsBoundaryTrace.comp_ae_eq_top {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω)
  {T :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω ⊤) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ ⊤ (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hT : AnalysisBase.Sobolev.IsBoundaryTrace Ω ⊤ T) {θ : ℝ → ℝ} {L : NNReal}
  (hθ : LipschitzWith L θ) (u v : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω ⊤))
  (hv :
    ↑↑(TauCeti.W1p.value v) =ᵐ[MeasureTheory.volume.restrict ↑Ω] fun z =>
      θ (↑↑(TauCeti.W1p.value u) z)) :
  ↑↑(T v) =ᵐ[AnalysisBase.Sobolev.boundaryMeasure ↑Ω] fun z => θ (↑↑(T u) z)
```

**Proof record:** [[Lipschitz-Domain-Trace-Composition-Top.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
