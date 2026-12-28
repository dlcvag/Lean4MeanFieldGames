---
type: "theorem"
title: "Separability of the dual of the torus Sobolev space"
summary: "For 1 < p < ∞ the continuous dual of the torus Sobolev space is separable."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.separableSpace_dual"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-DUAL-SEPARABILITY"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

For every $d\ge 0$ and $1 < p < \infty$, the continuous dual of the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$
over [[Torus-Measure|normalized Haar measure]],
with its operator-norm topology, is separable.

## Why it matters

A separable dual gives a metrizable weak topology on bounded sets, which is how
[[Torus-Sobolev-Weak-Subsequence]] extracts subsequences.

## Proof idea

The dual of $L^p$ is separable ([[Lp-Dual-Separable]]), and so is the dual of the
finite product. By Hahn–Banach, every functional on the Sobolev subspace extends to the
product, so restriction maps a separable space continuously onto the Sobolev dual.

## Fidelity

Consequence of reflexivity and separability, Brezis, Corollary 3.27, pp. 73–74, together
with Proposition 9.1, p. 264. The Lean proof uses finite-product duals and restriction
instead. At $p = \infty$ the theorem fails for $d \ge 1$ (compare Brezis 2011, Theorem 3.26, printed p. 73, and Proposition 9.1, printed p. 264): since $W^{1,\infty}(\mathbb T^d)$ is not separable for $d \ge 1$ (see [[Torus-Sobolev-Separability]]), its strong dual $(W^{1,\infty}(\mathbb T^d))^*$ is not separable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.separableSpace_dual`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.separableSpace_dual {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p)
  (hp_top : p ≠ ⊤) :
  TopologicalSpace.SeparableSpace (StrongDual ℝ ↥(AnalysisBase.Sobolev.Torus.W1p d p))
```

**Proof record:** [[Torus-Sobolev-Dual-Separability.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
