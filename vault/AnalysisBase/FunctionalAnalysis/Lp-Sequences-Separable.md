---
type: "theorem"
title: "Separability of the Sequence Spaces l^p, c_0, and c"
summary: "The real sequence spaces l^p for 1 <= p < infty, c_0 of null sequences, and c of convergent sequences are all separable."
tags: ["analysis", "functional-analysis", "sequence-spaces", "separability"]
aliases: ["Brezis Proposition 11.16"]
lean: ["AnalysisBase.FunctionalAnalysis.separableSpace_lp_and_c0_and_c"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

For every $p \in [1, \infty)$ (that is, $p \in [0, \infty]$ with $1 \le p$ and $p \ne \infty$):
- the sequence space $\ell^p(\mathbb{N}, \mathbb{R})$ is separable;
- the subspace $c_0 = \{x \in \ell^\infty(\mathbb{N}, \mathbb{R}) \mid x_n \to 0\}$ is separable;
- the subspace $c = \{x \in \ell^\infty(\mathbb{N}, \mathbb{R}) \mid \exists l \in \mathbb{R},\; x_n \to l\}$ is separable.

## Why it matters

These concrete sequence spaces are the standard testing ground for Banach-space theory (duality, reflexivity, and non-reflexive counterexamples), and their separability makes their dual unit balls weak-* metrizable.

## Proof idea

For $1 \le p < \infty$, finitely supported sequences are dense in $\ell^p(\mathbb{N}, \mathbb{R})$ and form a countable union of continuous images of $\mathbb{R}^n$, which is separable. For $c$ (and hence its subspace $c_0$), every convergent sequence $x$ with limit $l$ is the $\ell^\infty$-limit of the eventually constant truncations $l \cdot \mathbf{1} + \sum_{k < n} (x_k - l) e_k$, which lie in a countable union of continuous images of $\mathbb{R}^n \times \mathbb{R}$.

## Fidelity

This is Brezis (2011), Proposition 11.16, printed p. 358. The spaces $c_0$ and $c$ are represented as subtypes of Mathlib's `lp (fun _ : ℕ => ℝ) ⊤`. Vacuity check: holds for all `p : ℝ≥0∞` with `[Fact (1 ≤ p)]` and `p ≠ ⊤`, with no partial operations.

**Why $p=\infty$ is excluded.** The statement is for $1\le p<\infty$ because $\ell^\infty(\mathbb{N},\mathbb{R})$ is not separable (Brezis, Chapter 11, Proposition 11.17, which follows Proposition 11.16 on printed p. 358): the indicator sequences $1_A$ of the subsets $A\subseteq\mathbb{N}$ are uncountably many and any two distinct ones are at distance $1$ in $\ell^\infty$, so no countable set is dense. The subspaces $c_0$ and $c$ of $\ell^\infty$ are separable and are part of the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals`

**Lean:** `AnalysisBase.FunctionalAnalysis.separableSpace_lp_and_c0_and_c`, in `AnalysisBase.FunctionalAnalysis.SequenceDuals`

```lean
AnalysisBase.FunctionalAnalysis.separableSpace_lp_and_c0_and_c (p : ENNReal) [Fact (1 ≤ p)]
  (hp : p ≠ ⊤) :
  TopologicalSpace.SeparableSpace ↥(lp (fun x => ℝ) p) ∧
    TopologicalSpace.SeparableSpace { x // Filter.Tendsto (fun n => ↑x n) Filter.atTop (nhds 0) } ∧
      TopologicalSpace.SeparableSpace
        { x // ∃ l, Filter.Tendsto (fun n => ↑x n) Filter.atTop (nhds l) }
```

**Proof record:** [[Lp-Sequences-Separable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
