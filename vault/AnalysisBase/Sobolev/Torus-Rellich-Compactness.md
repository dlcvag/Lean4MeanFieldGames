---
type: "theorem"
title: "Rellich compactness on the torus"
summary: "For 1 <= p < infinity, the values of a bounded subset of W^{1,p} of the torus form a relatively compact subset of Lp."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_rellich_compact"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusRellich"
task: "TORUS-RELLICH-COMPACTNESS"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $1\le p<\infty$. If $S$ is a bounded subset of the [[Torus-Sobolev-Space]] $W^{1,p}(\mathbb T^d)$, for its maximum graph norm, then the set of values $\{u:u\in S\}$ has compact closure in $L^p(\mathbb T^d)$, with normalized Haar measure from [[Torus-Measure]].

## Why it matters

It is the compact embedding of $W^{1,p}(\mathbb T^d)$ into $L^p(\mathbb T^d)$, used to extract strongly convergent subsequences in existence proofs; see [[Torus-Rellich-Subsequence]].

## Proof idea

Use a periodic translation compactness criterion, proved directly rather than through the Euclidean Kolmogorov–Riesz theorem, which does not apply to nonzero periodic functions on $\mathbb R^d$. Convolution with a fixed mollifier maps the bounded set to uniformly bounded, equicontinuous continuous functions, compact by Arzelà–Ascoli. [[Torus-Sobolev-Translation-Estimate]] makes the mollification error uniformly small, which gives a finite $L^p$ net for the original set.

## Fidelity

Periodic adaptation of Evans, §5.7, Theorem 1, p. 286, with proof on pp. 287–289 and the remark on p. 289 on compactness into $L^p$; and of Brezis, Theorem 9.16, pp. 285–286. Neither book states it on the torus. Both cited compactness results include $p=\infty$, whereas this statement deliberately retains only $1\le p<\infty$. The endpoint $p=1$ is included. Boundedness is in the maximum graph norm; no pointwise bound is assumed.

The finite exponent restriction follows the proof route described here: [[Torus-Sobolev-Translation-Estimate]] is obtained by approximation by smooth periodic functions in the Sobolev graph norm, and then controls the mollification error. Such smooth approximation is not available in general in $W^{1,\infty}$ in positive dimension. This is a restriction of the chosen approach, not a failure of compactness at the endpoint. The endpoint is true on the torus: a bounded set in $W^{1,\infty}$ has uniformly bounded, equi-Lipschitz continuous representatives, so Arzelà–Ascoli gives compactness of their closure in the uniform norm and hence in $L^\infty$. The endpoint $p=\infty$ is left to a separate result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusRellich`

**Lean:** `AnalysisBase.Sobolev.torus_rellich_compact`, in `AnalysisBase.Sobolev.TorusRellich`

```lean
AnalysisBase.Sobolev.torus_rellich_compact {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
  {s : Set ↥(AnalysisBase.Sobolev.Torus.W1p d p)} (hs : Bornology.IsBounded s) :
  IsCompact (closure (⇑AnalysisBase.Sobolev.Torus.value '' s))
```

**Proof record:** [[Torus-Rellich-Compactness.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
