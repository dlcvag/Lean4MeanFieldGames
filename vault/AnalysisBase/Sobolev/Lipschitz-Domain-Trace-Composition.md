---
type: "theorem"
title: "The trace of a Lipschitz function of a Sobolev function"
summary: "On a bounded Lipschitz domain, if v = θ ∘ u with θ Lipschitz, then Tv = θ ∘ Tu; in particular T((u − k)⁺) = (Tu − k)⁺, and (u − k)⁺ lies in W^{1,p}(Ω)."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "truncation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.IsBoundaryTrace.comp_ae_eq", "AnalysisBase.Sobolev.IsBoundaryTrace.posPart_sub_ae_eq", "AnalysisBase.Sobolev.exists_value_eq_posPart_sub"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["KiSt00"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary ([[Lipschitz-Boundary]]),
$1\le p<\infty$, $T$ a trace operator ([[Boundary-Trace-Definitions]],
[[Lipschitz-Domain-Trace]]) and $\theta:\mathbb R\to\mathbb R$
Lipschitz. If $u,v\in W^{1,p}(\Omega)$ and $v=\theta\circ u$ almost everywhere in $\Omega$, then
$Tv=\theta\circ Tu$ almost everywhere on $\partial\Omega$. In particular, for every $k\in\mathbb R$
the function $(u-k)^+$ lies in $W^{1,p}(\Omega)$ and $T\big((u-k)^+\big)=(Tu-k)^+$.

The membership $(u-k)^+\in W^{1,p}(\Omega)$ holds for every $1\le p\le\infty$ on a bounded open
set, with no condition on the boundary. The trace statements also hold at $p=\infty$, with a
different proof, and are stated separately in [[Lipschitz-Domain-Trace-Composition-Top]].

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

Truncation is the basic operation of De Giorgi and Stampacchia methods; this says that the boundary
values of the truncation are the truncation of the boundary values, which is what lets boundary
conditions pass to truncations.

## Proof idea

In each chart the averages of $u$ over the segments of length $h$ above a boundary point converge
in $L^1$ to $Tu$ ([[Lipschitz-Domain-Trace]], Step 3), with error at most
$\int_{S_h}|\nabla u|/h\cdot h$. Then
$|Tv-\theta(Tu)|\le |Tv-v|+\operatorname{Lip}\theta\,|u-Tu|$ averaged over the segments, and both
terms tend to $0$.

For the membership, the weak gradient of $(u-k)^+$ is $\mathbf 1_{\{u>k\}}\nabla u$, by the
truncation lemma in $W^{1,1}(\Omega)\supseteq W^{1,p}(\Omega)$ ($\Omega$ has finite measure), and
$|(u-k)^+|\le|u|+|k|$, $|\mathbf 1_{\{u>k\}}\nabla u|\le|\nabla u|$ put value and gradient in
$L^p(\Omega)$.

## Fidelity

Kinderlehrer and Stampacchia, *An Introduction to Variational Inequalities and Their Applications*
(SIAM, 2000), Chapter II, Appendix A, prove that $\max(u,0)$ and $\theta(u)$ lie in $H^{1,s}(\Omega)$,
with the chain rule, for $\theta$ Lipschitz with finitely many corners (Theorem A.1, Corollaries A.5
and A.6, pp. 50–54). They do not state that the trace commutes with $\theta$; the statement here is
the boundary counterpart of those results, for $1\le p<\infty$ and Lipschitz $\partial\Omega$. Their
trace discussion (p. 55) is on a flat piece of boundary and notes that the traces on the parallel
slices $x_N=\varepsilon$ converge to the trace; the proof here uses the same idea, averages over
vertical segments in each chart, instead of their absolutely continuous representatives
(Lemma A.2). This deviation from the source's proof was approved by the owner on 2026-11-26. The
membership $\theta\circ u\in W^{1,p}(\Omega)$ for a general Lipschitz $\theta$ is a hypothesis
here, since the chain rule for Lipschitz $\theta$ is not in the library; for the truncation it is
proved. No source prints the trace statements: they are consequences proved here, and carry the tag
`project-lemma`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.IsBoundaryTrace.comp_ae_eq`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.IsBoundaryTrace.comp_ae_eq {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
  {T :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hT : AnalysisBase.Sobolev.IsBoundaryTrace Ω p T) {θ : ℝ → ℝ} {L : NNReal}
  (hθ : LipschitzWith L θ) (u v : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p))
  (hv :
    ↑↑(TauCeti.W1p.value v) =ᵐ[MeasureTheory.volume.restrict ↑Ω] fun z =>
      θ (↑↑(TauCeti.W1p.value u) z)) :
  ↑↑(T v) =ᵐ[AnalysisBase.Sobolev.boundaryMeasure ↑Ω] fun z => θ (↑↑(T u) z)
```

**Proof record:** [[Lipschitz-Domain-Trace-Composition.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
