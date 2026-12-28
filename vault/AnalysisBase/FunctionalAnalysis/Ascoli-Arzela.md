---
type: "theorem"
title: "The Ascoli--Arzela compactness theorem"
summary: "A norm-bounded and uniformly equicontinuous subset of C(K, R) on a compact metric space K has compact closure."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isCompact_closure_of_bounded_equicontinuous"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.AscoliArzela"
sources: ["brezisFunctionalAnalysisSobolev2010"]
restates_mathlib: "BoundedContinuousFunction.arzela_ascoli₂"
authored_by: ["antigravity", "claude"]
---

## Statement

Let $K$ be a compact metric space and let $\mathcal{H} \subset C(K, \mathbb{R})$ be a set of continuous real-valued functions on $K$, where $C(K, \mathbb{R})$ carries the supremum norm. Assume that there exists $M \in \mathbb{R}$ such that $\|f\| \le M$ for all $f \in \mathcal{H}$, and that for every $\varepsilon > 0$ there exists $\delta > 0$ such that for all $f \in \mathcal{H}$ and all $x, y \in K$,
$$d(x, y) < \delta \implies |f(x) - f(y)| < \varepsilon.$$
Then the closure $\overline{\mathcal{H}}$ in $C(K, \mathbb{R})$ is compact.

## Why it matters

Ascoli--Arzela is the fundamental strong-compactness criterion in spaces of continuous functions: Hölder and Sobolev embeddings, Schauder fixed-point arguments, and vanishing-viscosity limits in Hamilton--Jacobi and mean-field-game systems extract uniform subsequential limits via uniform bounds and equicontinuity.

## Proof idea

Uniform equicontinuity and the uniform bound $\|f\| \le M$ pass from $\mathcal{H}$ to its closure $\overline{\mathcal{H}}$ in $C(K, \mathbb{R})$. Transporting $\overline{\mathcal{H}}$ along the isometric equivalence between $C(K, \mathbb{R})$ and bounded continuous functions $K \to_b \mathbb{R}$ (with values in the compact interval $[-M, M]$ when $M \ge 0$, or the empty set when $\mathcal{H} = \emptyset$ and $M < 0$ is replaced by a valid bound) reduces the statement to Mathlib's `BoundedContinuousFunction.arzela_ascoli₂`.

## Fidelity

Brezis (2011), Theorem 4.25, equation (21), printed p. 111. Here $C(K)$ is `C(K, ℝ)` equipped with its `CompactSpace K` supremum norm, boundedness is written explicitly as `∃ M : ℝ, ∀ f ∈ H, ‖f‖ ≤ M` (which also holds when `H = ∅`), and uniform equicontinuity matches Brezis's equation (21) verbatim.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.AscoliArzela`

**Lean:** `AnalysisBase.FunctionalAnalysis.isCompact_closure_of_bounded_equicontinuous`, in `AnalysisBase.FunctionalAnalysis.AscoliArzela`

```lean
AnalysisBase.FunctionalAnalysis.isCompact_closure_of_bounded_equicontinuous.{u_1} {K : Type u_1}
  [MetricSpace K] [CompactSpace K] (H : Set C(K, ℝ)) (hbd : ∃ M, ∀ f ∈ H, ‖f‖ ≤ M)
  (heq : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ H, ∀ (x y : K), dist x y < δ → |f x - f y| < ε) :
  IsCompact (closure H)
```

**Proof record:** [[Ascoli-Arzela.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
