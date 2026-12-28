---
type: "theorem"
title: "The trace is bounded by the essential supremum"
summary: "On a bounded Lipschitz domain, if u ≤ m almost everywhere in Ω, then Tu ≤ m almost everywhere on ∂Ω: ess sup over ∂Ω of Tu ≤ ess sup over Ω of u."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "maximum-principle", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.IsBoundaryTrace.ae_le_of_ae_le"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["KiSt00"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary ([[Lipschitz-Boundary]]),
$1\le p<\infty$, $T$ a trace operator ([[Boundary-Trace-Definitions]],
[[Lipschitz-Domain-Trace]]), $u\in W^{1,p}(\Omega)$ and
$m\in\mathbb R$. If $u\le m$ almost everywhere in $\Omega$, then $Tu\le m$ almost everywhere on
$\partial\Omega$ for the surface measure. Equivalently,
$\operatorname{ess\,sup}_{\partial\Omega}Tu\le\operatorname{ess\,sup}_\Omega u$.

The endpoint $p=\infty$ holds too, with a different proof, and is stated separately in
[[Lipschitz-Domain-Trace-Maximum-Top]].

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

Bounds inside the domain give bounds for the boundary values, as used in maximum principles and
comparison arguments.

## Proof idea

In each chart, $(Tu-m)^+$ at a boundary point is at most the average of $|u-Tu|$ over the segment of
length $h$ above it, since $u\le m$ there; these averages tend to $0$ in $L^1$
([[Lipschitz-Domain-Trace]], Step 3).

## Fidelity

Kinderlehrer and Stampacchia (SIAM, 2000), Chapter II, §5, define $\sup_E u$ in the sense of $H^1$
from their Definition 5.1 (p. 35) and use $\sup_{\partial\Omega}u$ in that sense in the weak maximum
principle (Proposition 5.3); they do not state this inequality for the trace. The proof here, by
vertical averages in each chart, is not theirs; this deviation was approved by the owner on
2026-11-26. The statement is given for a level $m$ rather than with `essSup`, which avoids the
conventions for unbounded functions. No source prints this inequality: it is a consequence proved
here, and carries the tag `project-lemma`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.IsBoundaryTrace.ae_le_of_ae_le`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.IsBoundaryTrace.ae_le_of_ae_le {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
  {T :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hT : AnalysisBase.Sobolev.IsBoundaryTrace Ω p T)
  (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)) {m : ℝ}
  (hu :
    ∀ᵐ (z : AnalysisBase.Domains.Ambient (n + 1)) ∂MeasureTheory.volume.restrict ↑Ω,
      ↑↑(TauCeti.W1p.value u) z ≤ m) :
  ∀ᵐ (z : AnalysisBase.Domains.Ambient (n + 1)) ∂AnalysisBase.Sobolev.boundaryMeasure ↑Ω,
    ↑↑(T u) z ≤ m
```

**Proof record:** [[Lipschitz-Domain-Trace-Maximum.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
