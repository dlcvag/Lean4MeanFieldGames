---
type: "theorem"
title: "The trace theorem on Lipschitz domains at $p=\\infty$"
summary: "On a bounded open set with Lipschitz boundary there is a unique bounded linear trace operator W^{1,∞}(Ω) → L^∞(∂Ω, H^n) giving the boundary values of functions continuous up to the boundary."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_isBoundaryTrace_top", "AnalysisBase.Sobolev.IsBoundaryTrace.unique_top"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]). There is a continuous linear operator
$T:W^{1,\infty}(\Omega)\to L^\infty(\partial\Omega,\mathcal H^n)$ such that $Tu=f$ on
$\partial\Omega$ whenever $u$ agrees almost everywhere in $\Omega$ with a function $f$ continuous on
$\overline\Omega$, and there is only one such operator.

Trace operators are defined in [[Boundary-Trace-Definitions]], and the Sobolev spaces are
those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

This is the endpoint $p=\infty$ of [[Lipschitz-Domain-Trace]], which plan.md section 14 asks for
since the result holds there.

## Proof idea

By Morrey's inequality at $p=\infty$ ([[Lipschitz-Domain-Morrey]]), every $u\in W^{1,\infty}(\Omega)$
agrees almost everywhere in $\Omega$ with a Lipschitz function $f_u$ on $\mathbb R^{n+1}$ with
$|f_u|\le C\|u\|_{W^{1,\infty}(\Omega)}$. Two functions continuous on $\overline\Omega$ that agree
almost everywhere in $\Omega$ agree on $\overline\Omega$, since a nonempty open subset of $\Omega$
has positive measure. So $u\mapsto f_u|_{\partial\Omega}$ is well defined, linear, bounded by $C$,
and equal to $f$ on $\partial\Omega$ whenever $u=f$ almost everywhere with $f$ continuous on
$\overline\Omega$. Uniqueness: every $u$ has such an $f$, namely $f_u$, so the defining property
fixes $Tu$.

## Fidelity

No source prints this statement: it is a consequence proved here, and carries the tag
`project-lemma`. Evans and Gariepy, §4.3, Theorem 4.6(i), pp. 156–158, state the trace theorem for
$1\le p<\infty$, the source of [[Lipschitz-Domain-Trace]]. At $p=\infty$ the density argument fails,
since smooth functions are not dense in $W^{1,\infty}(\Omega)$, and the proof is different, so the
endpoint is a separate result. The ambient dimension is $n+1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.exists_isBoundaryTrace_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.exists_isBoundaryTrace_top {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) :
  ∃ T, AnalysisBase.Sobolev.IsBoundaryTrace Ω ⊤ T
```

**Proof record:** [[Lipschitz-Domain-Trace-Top.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
