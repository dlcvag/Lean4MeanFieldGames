---
type: "theorem"
title: "Rellich compactness on the torus at infinity"
summary: "The values of a bounded subset of the torus Sobolev space at exponent infinity have compact closure in the essential supremum norm."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_rellich_compact_top"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusLipschitz"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

Let $d\in\mathbb N$, including $d=0$, and let $S$ be a bounded subset of the
real [[Torus-Sobolev-Space]] $W^{1,\infty}(\mathbb T^d)$ with its maximum graph
norm. Write $v(u)$ for the value of a Sobolev element $u$ in
$L^\infty(\mathbb T^d)$, using the normalized Haar measure of [[Torus-Measure]].
Then
$$
\overline{\{v(u):u\in S\}}^{\,L^\infty}
\quad\text{is compact in the }L^\infty\text{ norm topology}.
$$

## Why it matters

This is the endpoint compact embedding into $L^\infty(\mathbb T^d)$. It gives
the convergent subsequences in [[Torus-Rellich-Subsequence-Top]] and complements
[[Torus-Rellich-Compactness]].

## Proof idea

Each Sobolev value has a continuous representative with a Lipschitz Euclidean
lift, obtained from $W^{1,1}$ mollifications retaining the original essential
bounds. Boundedness in the maximum graph norm bounds every value and every
coordinate weak derivative uniformly over $S$. The representatives are therefore
uniformly bounded and equicontinuous. Their closed bounded family with a fixed
Lipschitz constant is compact by Arzelà–Ascoli. The continuous map taking a
representative to its $L^\infty$ class has compact image containing the value
image of $S$. Its closedness then contains the closure of that value image,
which is a closed subset of a compact set.

## Fidelity

Periodic adaptation of Brezis (2011), Theorem 9.16, printed pp. 285–286, and
Evans (2010), §5.7, Theorem 1, p. 286, with its compactness remark on p. 289.
Both sources assume a bounded open Euclidean domain with $C^1$ boundary.
Brezis's $p>d$ case embeds compactly into $C(\overline\Omega)$ and hence into
$L^\infty$ at the endpoint. Evans's numbered theorem assumes $1\le p<d$;
the remark on p. 289 extends compactness into $L^p$ to $1\le p\le\infty$.
This note treats only $p=\infty$.

The torus with normalized Haar measure replaces a bounded Euclidean domain and
its boundary assumptions. Functions are real-valued. Boundedness uses the
maximum graph norm, equivalent to the sources' Sobolev norm conventions. The
conclusion is compact closure of the value image in the strong $L^\infty$ norm.
The representatives and their uniform bounds are supplied by Sobolev membership;
no additional regularity or pointwise hypothesis is imposed. The proof does not
use smooth density in the endpoint graph norm. Dimension zero is included.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLipschitz`

**Lean:** `AnalysisBase.Sobolev.torus_rellich_compact_top`, in `AnalysisBase.Sobolev.TorusLipschitz`

```lean
AnalysisBase.Sobolev.torus_rellich_compact_top {d : ℕ}
  {s : Set ↥(AnalysisBase.Sobolev.Torus.W1p d ⊤)} (hs : Bornology.IsBounded s) :
  IsCompact (closure (⇑AnalysisBase.Sobolev.Torus.value '' s))
```

**Proof record:** [[Torus-Rellich-Compactness-Top.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
