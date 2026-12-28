---
type: "theorem"
title: "Separability of the torus Sobolev space"
summary: "For every finite exponent 1 ≤ p < ∞, the torus Sobolev space is separable."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.separableSpace"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-SEPARABILITY"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

For every $d\ge 0$ and $1\le p<\infty$, the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$ over
[[Torus-Measure|normalized Haar measure]] is separable.

## Why it matters

Separability, with [[Torus-Sobolev-Reflexivity]], gives sequential rather than net
compactness, and allows countable dense families of tests.

## Proof idea

Normalized Haar measure is separable, so $L^p$ is second countable for finite $p$. A
finite product of such spaces, and any subspace of it, is again second countable.

## Fidelity

Periodic analogue of Brezis, Proposition 9.1, p. 264, which includes $p=1$. The case
$p=\infty$ is excluded, as in the source. At $p = \infty$ separability fails for $d \ge 1$ (compare Brezis 2011, Proposition 9.1, printed p. 264): translates in the first coordinate of the $1$-periodic tent function on $\mathbb R$ with derivative $\mathbf{1}_{(0, 1/2)} - \mathbf{1}_{(1/2, 1)}$ form an uncountable family in $W^{1,\infty}(\mathbb T^d)$ whose coordinate gradients $D_1$ have pairwise $L^\infty$-distance $2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.separableSpace`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.separableSpace {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
  TopologicalSpace.SeparableSpace ↥(AnalysisBase.Sobolev.Torus.W1p d p)
```

**Proof record:** [[Torus-Sobolev-Separability.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
