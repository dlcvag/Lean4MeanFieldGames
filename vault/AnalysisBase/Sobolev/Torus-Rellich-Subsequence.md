---
type: "theorem"
title: "Strongly convergent subsequences on the torus"
summary: "For 1 <= p < infinity, every bounded sequence in W^{1,p} of the torus has a subsequence whose values converge strongly in Lp."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_rellich_subsequence"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusRellich"
task: "TORUS-RELLICH-SUBSEQUENCE"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $1\le p<\infty$. If $(u_n)$ is a bounded sequence in the [[Torus-Sobolev-Space]] $W^{1,p}(\mathbb T^d)$, then there are $f\in L^p(\mathbb T^d)$, with normalized Haar measure from [[Torus-Measure]], and a strictly increasing $\varphi:\mathbb N\to\mathbb N$ such that the values $u_{\varphi(n)}$ converge to $f$ in $L^p(\mathbb T^d)$. At $p=1$ the statement does not assert that $f$ is in $W^{1,1}(\mathbb T^d)$.

## Why it matters

This is the sequential form of [[Torus-Rellich-Compactness]], the form in which compactness is used in existence arguments.

## Proof idea

The closure of the set of values is compact by [[Torus-Rellich-Compactness]], and compact sets in a metric space are sequentially compact.

## Fidelity

Sequential consequence of Evans, §5.7, Theorem 1 and proof, pp. 286–289, including the remark on p. 289, and Brezis, Theorem 9.16, pp. 285–286, adapted to the torus. Both sources include $p=\infty$ in their compact embedding into $L^p$, whereas this statement deliberately retains only $1\le p<\infty$. The limit is only asserted to lie in $L^p$, which is necessary at $p=1$, where a bounded sequence in $W^{1,1}$ can converge in $L^1$ to a function with a jump.

The restriction to finite exponents is inherited from [[Torus-Rellich-Compactness]] and its proposed proof through [[Torus-Sobolev-Translation-Estimate]] and smooth approximation in the Sobolev graph norm. Smooth periodic functions are not dense in that norm in $W^{1,\infty}$ in positive dimension. Nevertheless, the subsequence conclusion is true at $p=\infty$: boundedness in $W^{1,\infty}$ gives uniformly bounded, equi-Lipschitz continuous representatives, and Arzelà–Ascoli supplies a uniformly convergent subsequence, hence convergence in $L^\infty$. That endpoint is left to a separate result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusRellich`

**Lean:** `AnalysisBase.Sobolev.torus_rellich_subsequence`, in `AnalysisBase.Sobolev.TorusRellich`

```lean
AnalysisBase.Sobolev.torus_rellich_subsequence {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
  {u : ℕ → ↥(AnalysisBase.Sobolev.Torus.W1p d p)} (hu : Bornology.IsBounded (Set.range u)) :
  ∃ f φ,
    StrictMono φ ∧
      Filter.Tendsto (fun n => AnalysisBase.Sobolev.Torus.value (u (φ n))) Filter.atTop (nhds f)
```

**Proof record:** [[Torus-Rellich-Subsequence.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
