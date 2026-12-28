---
type: "theorem"
title: "Strongly convergent subsequences on the torus at infinity"
summary: "Every bounded sequence in the torus Sobolev space at exponent infinity has a subsequence whose values converge in the essential supremum norm."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_rellich_subsequence_top"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusLipschitz"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let $(u_n)_{n\in\mathbb N}$ be a
sequence in the real [[Torus-Sobolev-Space]] $W^{1,\infty}(\mathbb T^d)$ whose
range is bounded in the maximum graph norm. Write $v(u_n)$ for its values in
$L^\infty(\mathbb T^d)$, using the normalized Haar measure of [[Torus-Measure]].
There exist $f\in L^\infty(\mathbb T^d)$ and a strictly increasing map
$\varphi:\mathbb N\to\mathbb N$ such that
$$
\lim_{n\to\infty}\|v(u_{\varphi(n)})-f\|_{L^\infty}=0.
$$

## Why it matters

This is the sequential form of [[Torus-Rellich-Compactness-Top]], useful for
passing to limits of bounded Sobolev sequences. It supplies the endpoint
complementary to [[Torus-Rellich-Subsequence]].

## Proof idea

Apply [[Torus-Rellich-Compactness-Top]] to the range of the sequence. Its value
image has compact closure in a metric space, so sequential compactness gives a
convergent subsequence indexed by a strictly increasing map.

## Fidelity

Sequential consequence of the periodic adaptation of Brezis (2011), Theorem
9.16, printed pp. 285–286, and Evans (2010), §5.7, Theorem 1 and proof,
pp. 286–289. Evans's endpoint assertion is in the remark on p. 289; the
numbered theorem is restricted to $1\le p<d$.

Only $p=\infty$ is asserted here. The setting is the real Sobolev space on the
unit torus with normalized Haar measure and the equivalent maximum graph norm.
As in [[Torus-Rellich-Compactness-Top]], the sources' bounded open Euclidean
domains with $C^1$ boundary are replaced by the torus. Convergence is in the
strong $L^\infty$ norm. The conclusion only asserts an $L^\infty$
limit; it does not assert Sobolev membership of the limit or convergence of
the weak gradients. The extraction is explicitly indexed by a strictly
increasing map on $\mathbb N$, and dimension zero is included.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLipschitz`

**Lean:** `AnalysisBase.Sobolev.torus_rellich_subsequence_top`, in `AnalysisBase.Sobolev.TorusLipschitz`

```lean
AnalysisBase.Sobolev.torus_rellich_subsequence_top {d : ℕ}
  {u : ℕ → ↥(AnalysisBase.Sobolev.Torus.W1p d ⊤)} (hu : Bornology.IsBounded (Set.range u)) :
  ∃ f φ,
    StrictMono φ ∧
      Filter.Tendsto (fun n => AnalysisBase.Sobolev.Torus.value (u (φ n))) Filter.atTop (nhds f)
```

**Proof record:** [[Torus-Rellich-Subsequence-Top.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
