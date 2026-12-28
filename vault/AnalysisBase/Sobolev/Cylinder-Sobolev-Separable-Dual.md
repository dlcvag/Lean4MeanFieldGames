---
type: "theorem"
title: "Separable dual of the cylinder Sobolev graph"
summary: "For 1 < p < ∞ the strong dual of the cylinder Sobolev graph is separable."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.sobolevGraph_separableDual"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-SOBOLEV-SEPARABLE-DUAL"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$ and $1 < p < \infty$. The strong dual $W^*$ of
the [[Cylinder-Sobolev-Space|cylinder Sobolev graph]], built on $L^p$ of the [[Cylinder-Measure|cylinder measure]], is separable in its norm topology.

## Why it matters

A separable dual makes the weak topology metrizable on bounded sets, so weak
compactness from [[Cylinder-Sobolev-Reflexive]] can be used sequentially.

## Proof idea

The dual of $L^p(\mu_{d,T})$ is separable ([[Lp-Dual-Separable]]), since the cylinder
measure is finite and separable. A finite product therefore has separable dual, and by the
Hahn–Banach theorem every functional on the closed graph extends to the product, so the
restriction map onto $W^*$ is surjective and continuous; its image of a dense countable set is
dense.

## Fidelity

Brezis, Proposition 3.25 and Corollary 3.27, printed pp. 73–74, relate separability of a
space and its dual; the present statement is a project corollary for a closed subspace of a
finite product, not a numbered theorem in the source. The exponent hypotheses `1 < p` and
`p ≠ ⊤` are explicit. All real $T$ are allowed; when $T\le0$ the cylinder measure is zero and the statement holds trivially. The exponent condition `Fact (1 ≤ p)` includes $p=\infty$. At $p = \infty$ the theorem fails for $T > 0$ (compare Brezis 2011, Theorem 3.26, printed p. 73, and Proposition 9.1, printed p. 264): the spatially constant elements $u_s(t, x) = \max(t - s, 0)$ for $s \in (0, T)$ lie in `SobolevGraph d T ⊤` with time derivatives $\partial_t u_s = \mathbf{1}_{(s, T)}$ at pairwise $L^\infty$-distance $1$, so `SobolevGraph d T ⊤` is not separable and hence its strong dual is not separable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.sobolevGraph_separableDual`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.sobolevGraph_separableDual (d : ℕ) (T : ℝ) (p : ENNReal)
  [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
  TopologicalSpace.SeparableSpace (StrongDual ℝ (AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p))
```

**Proof record:** [[Cylinder-Sobolev-Separable-Dual.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
