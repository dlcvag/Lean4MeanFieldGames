---
type: "theorem"
title: "Torus weak derivatives vanish on every level set"
summary: "For a torus Sobolev function, including p = infinity, every coordinate weak derivative vanishes almost everywhere on each fixed level set."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_gradient_eq_zero_on_level_set"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusChainRule"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, $1\le p\le\infty$, and let $u$ belong to the
[[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$, with
[[Torus-Measure|normalized Haar measure]] $\mu$. Write $u(x)$ and $D_i u(x)$ for
representatives of its value and coordinate weak-derivative classes. For every
$c\in\mathbb R$ and every coordinate $i\in\{1,\ldots,d\}$,
$$
u(x)=c\quad\Longrightarrow\quad D_i u(x)=0
$$
for $\mu$-almost every $x\in\mathbb T^d$.

## Why it matters

This locality property justifies discarding the weak gradient on flat regions of a
Sobolev function. It is used when shifting truncation thresholds in nonlinear PDE estimates.

## Proof idea

Normalized Haar measure is finite, so the value and weak derivatives of $u$ belong to
$L^1$. Regard $u$ as an element of $W^{1,1}$, subtract the constant $c$, and apply
[[Torus-Weak-Gradient-Zero-On-Zero-Set]]. Its value is $u-c$ and its coordinate weak
derivatives agree almost everywhere with those of $u$.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §4.2.2, Theorem 4.4(iv), printed p. 153 (proof p. 155), states that the weak
gradient vanishes almost everywhere on the zero set for $1\le p<\infty$ on an open
subset of Euclidean space. This theorem adapts that result to the torus with normalized
Haar measure, allows any fixed level $c$, and includes $p=\infty$. Both extensions use
the finite-measure reduction to $W^{1,1}$ followed by subtraction of a constant; on an
unbounded Euclidean domain a nonzero constant need not belong to $L^p$.

The formal statement uses the value and coordinate-gradient projections of the Sobolev
graph, evaluated at chosen representatives of their native `Lp` classes. The source keeps
actual functions (Definition 4.2(iv), p. 144); its compactly supported $C^1$ weak tests
(p. 143) are replaced by smooth periodic tests in the torus definition. The implication
holds almost everywhere for each fixed $c$ and $i$; it does not assert a single exceptional
null set valid for all real levels. It is unchanged by replacing representatives on null
sets. The dimension may be zero, in which case there is no coordinate to quantify over.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusChainRule`

**Lean:** `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_level_set`, in `AnalysisBase.Sobolev.TorusChainRule`

```lean
AnalysisBase.Sobolev.torus_gradient_eq_zero_on_level_set {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (c : ℝ) (i : Fin d) :
  ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
    ↑↑(AnalysisBase.Sobolev.Torus.value u) x = c →
      ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x = 0
```

**Proof record:** [[Torus-Weak-Gradient-Zero-On-Level-Set.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
