---
type: "theorem"
title: "Compact Operators Map Weakly Convergent Sequences to Norm-Convergent Sequences"
summary: "A compact continuous linear operator between real or complex normed spaces maps every weakly convergent sequence to a norm-convergent sequence."
tags: ["analysis", "functional-analysis", "compact-operators", "weak-topology"]
aliases: ["Friedman Theorem 5.1.1"]
lean: ["AnalysisBase.FunctionalAnalysis.tendsto_of_isCompactOperator_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $X$ and $Y$ be normed vector spaces over $\mathbb{K}$, and let $T : X \to Y$ be a compact continuous $\mathbb{K}$-linear operator. If $(x_n)_{n \in \mathbb{N}}$ is a sequence in $X$ converging weakly to $x_0 \in X$ (meaning $f(x_n) \to f(x_0)$ for every $f \in X^*$), then $T(x_n) \to T(x_0)$ in norm in $Y$.

## Why it matters

This weak-to-strong continuity (complete continuity) of compact operators is the main mechanism by which weakly convergent sequences in Sobolev spaces (via Rellich–Kondrachov) yield strongly convergent sequences in lower-order spaces.

## Proof idea

By Banach–Steinhaus on $X^*$, the weakly convergent sequence $(x_n)$ is norm-bounded. If $T(x_n) \not\to T(x_0)$, there is a subsequence $(T(x_{\varphi(k)}))$ staying at distance at least $\varepsilon > 0$ from $T(x_0)$. By compactness of $T$, a further subsequence converges in norm to some $y \in Y$. Testing against $g \circ T \in X^*$ for every $g \in Y^*$ forces $g(y) = g(T x_0)$ and hence $y = T x_0$, a contradiction.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 5.1.1, printed p. 186 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). Neither $X$ nor $Y$ is assumed complete, and the weak limit $x_0$ is passed explicitly so the norm limit $T x_0$ is explicit. Vacuity check: holds for any compact continuous linear map between `RCLike 𝕜` normed spaces, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.tendsto_of_isCompactOperator_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.CompactComplements`

```lean
AnalysisBase.FunctionalAnalysis.tendsto_of_isCompactOperator_of_weakly_tendsto.{u_1, u_2, u_3}
  {𝕜 : Type u_1} {X : Type u_2} {Y : Type u_3} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (hT : IsCompactOperator ⇑T) {x : ℕ → X}
  {x₀ : X}
  (hweak : ∀ (f : StrongDual 𝕜 X), Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀))) :
  Filter.Tendsto (fun n => T (x n)) Filter.atTop (nhds (T x₀))
```

**Proof record:** [[Compact-Operator-Weak-To-Norm.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
