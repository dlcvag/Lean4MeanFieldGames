---
type: "theorem"
title: "Boundary inequalities on a portion of the boundary and the trace"
summary: "On a bounded Lipschitz domain, u ≤ k on ∂Ω ∩ B in the sense of W^{1,p}(Ω) (ζ(u − k)⁺ ∈ W^{1,p}_0 for nonnegative test functions ζ supported in the open set B) if and only if Tu ≤ k almost everywhere on ∂Ω ∩ B."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "boundary-values", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.IsBoundaryTrace.boundaryLEOn_iff"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["KiSt00", "GilTru"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary ([[Lipschitz-Boundary]]),
$1\le p<\infty$, $T$ a trace operator ([[Boundary-Trace-Definitions]],
[[Lipschitz-Domain-Trace]]), $u\in W^{1,p}(\Omega)$,
$k\in\mathbb R$ and $B$ open. Then $u\le k$ on $\partial\Omega\cap B$ in the sense of
$W^{1,p}(\Omega)$ ([[Boundary-Inequality-Sobolev-Sense]]) if and only if $Tu\le k$ almost
everywhere on $\partial\Omega\cap B$ for the surface measure.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

The Sobolev-sense relation needs no trace and works on any open set; on Lipschitz domains this
shows it is the natural pointwise condition on the boundary values, so results stated either way
apply to the other.

## Proof idea

For a nonnegative test function $\zeta$ supported in $B$,
$T\big(\zeta(u-k)^+\big)=\zeta(Tu-k)^+$ ([[Lipschitz-Domain-Trace-Composition]] and the same
argument for products with Lipschitz functions), and $\zeta(u-k)^+\in W^{1,p}_0(\Omega)$ if and only
if this trace vanishes ([[Lipschitz-Domain-Zero-Trace]]). It vanishes for every such $\zeta$ exactly
when $Tu\le k$ on $\partial\Omega\cap B$: one direction is immediate, and for the other countably
many bump functions positive on balls cover $B$.

## Fidelity

Kinderlehrer and Stampacchia (SIAM, 2000), Chapter II, Definition 5.1 (p. 35), define
"$u\ge0$ on $E\subseteq\overline\Omega$ in $H^1(\Omega)$" differently: $u$ is a limit in $H^1$ of
Lipschitz functions $u_n\ge0$ on $E$ (pointwise). That notion is sensitive to sets of capacity
zero rather than of surface measure zero, and is not the one used here; the relation proved here
is between the reading of [[Boundary-Inequality-Sobolev-Sense]] (Gilbarg and Trudinger, §8.1 and
§8.10) and the trace, and the equivalence with Kinderlehrer and Stampacchia's Definition 5.1 is not
proved. Their Lemma A.7 (p. 55), on a flat piece of boundary, is the counterpart of
[[Lipschitz-Domain-Zero-Trace]] used in this proof. The proof here (vertical averages) is not
theirs; this deviation was approved by the owner on 2026-11-26.

No source prints this equivalence: it is a consequence proved here, from
[[Lipschitz-Domain-Zero-Trace]] and [[Lipschitz-Domain-Trace-Composition]], and carries the tag
`project-lemma`.

The hypothesis $p<\infty$ is kept because the equivalence fails at $p=\infty$. Take
$\Omega=(-2,2)$, $B=(-\tfrac32,\tfrac32)$, $k=0$ and $u(x)=\max(0,1-|x|)$. Then
$u\in W^{1,\infty}(\Omega)$, and $\partial\Omega\cap B$ is empty, so the condition on the trace
holds. Choose $\zeta\in C^\infty_c(B)$ nonnegative and equal to $1$ on $[-1,1]$, so that
$\zeta(u-k)^+=u$. The Sobolev-sense inequality would put $u$ in the $W^{1,\infty}$-closure of
$C^\infty_c(\Omega)$. But $u'$ is $1$ on $(-1,0)$ and $-1$ on $(0,1)$, and for every
$\varphi\in C^\infty_c(\Omega)$ the continuity of $\varphi'$ at $0$ gives
$\|u'-\varphi'\|_{L^\infty}\ge1$, so $u$ is not in that closure. (This counterexample was given in
Codex's comparison of 3 December 2026.) The same failure of $W^{1,\infty}_0$ is the reason
[[Lipschitz-Domain-Zero-Trace]] keeps $p<\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.IsBoundaryTrace.boundaryLEOn_iff`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.IsBoundaryTrace.boundaryLEOn_iff {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
  {T :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hT : AnalysisBase.Sobolev.IsBoundaryTrace Ω p T)
  (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)) (k : ℝ)
  (B : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))) :
  AnalysisBase.Sobolev.BoundaryLEOn u k B ↔
    ∀ᵐ (z : AnalysisBase.Domains.Ambient (n + 1)) ∂AnalysisBase.Sobolev.boundaryMeasure ↑Ω,
      z ∈ ↑B → ↑↑(T u) z ≤ k
```

**Proof record:** [[Lipschitz-Domain-Trace-Boundary-Inequality.proof]]

## Lean dependencies

- [[Boundary-Inequality-Sobolev-Sense]]
- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
