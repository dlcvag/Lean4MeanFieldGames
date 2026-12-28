---
type: "theorem"
title: "Completeness of the torus Sobolev space"
summary: "The torus weak-gradient graph is norm closed in the product of Lp spaces, so the torus Sobolev space is a Banach space for every 1 ≤ p ≤ ∞."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.weakGradientGraph_closed", "AnalysisBase.Sobolev.Torus.instCompleteSpaceSubtypeAmbientMemSubmoduleRealW1p"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-COMPLETENESS"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

For every $d\ge 0$ and $1\le p\le\infty$, the weak-gradient graph of
[[Torus-Sobolev-Space]] is closed in $L^p(\mathbb T^d)\times L^p(\mathbb T^d)^d$, over [[Torus-Measure|normalized Haar measure]], with its
maximum norm. Hence $W^{1,p}(\mathbb T^d)$, with the inherited norm, is complete.

## Why it matters

Completeness is what makes $W^{1,p}(\mathbb T^d)$ usable for fixed-point, variational
and compactness arguments. It underlies [[Torus-Sobolev-Reflexivity]] and
[[Torus-Sobolev-Weak-Subsequence]].

## Proof idea

The graph is an intersection of kernels of continuous linear functionals, so it is
closed. A closed subspace of the complete product of $L^p$ spaces is complete.

## Fidelity

Periodic analogue of Brezis, Proposition 9.1, p. 264. The norm is the maximum of the
function and coordinate-derivative norms, which differs numerically from the textbook sum norm
but is equivalent to it.

The completeness claim is an anonymous instance in the Lean source. The challenge states it as
a theorem with the name Lean generates for that instance,
`instCompleteSpaceSubtypeAmbientMemSubmoduleRealW1p`. That name would change if the instance's
statement or the names it mentions changed, so naming the instance in the source would make
the target more robust.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.weakGradientGraph_closed`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.weakGradientGraph_closed (d : ℕ) (p : ENNReal) [Fact (1 ≤ p)] :
  IsClosed ↑(AnalysisBase.Sobolev.Torus.weakGradientGraph d p)
```

**Proof record:** [[Torus-Sobolev-Completeness.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
