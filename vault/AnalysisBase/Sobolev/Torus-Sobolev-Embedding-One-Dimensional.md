---
type: "theorem"
title: "One-dimensional torus Sobolev embedding into $L^\\infty$"
summary: "For every $1 \\le p \\le \\infty$, $W^{1,p}(\\mathbb{T}^1)$ embeds continuously into $L^\\infty(\\mathbb{T}^1)$."
tags: ["analysis", "sobolev-spaces", "torus", "embeddings", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_embedding_dim_one"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $1 \le p \le \infty$. There exists a constant $C > 0$ such that for every $u$ in the [[Torus-Sobolev-Space|one-dimensional torus Sobolev space]] $W^{1,p}(\mathbb{T}^1)$, the value of $u$ belongs to $L^\infty(\mathbb{T}^1)$ with respect to [[Torus-Measure|normalized Haar measure]] and satisfies
$$
\Vert u \Vert_{L^\infty(\mathbb{T}^1)} \le C \Vert u \Vert_{W^{1,p}(\mathbb{T}^1)}.
$$

## Why it matters

Provides uniform essential boundedness of one-dimensional periodic Sobolev functions across all exponents $1 \le p \le \infty$.

## Proof idea

First lower $u \in W^{1,p}(\mathbb{T}^1)$ to $W^{1,1}(\mathbb{T}^1)$ via `monoExponent`. For smooth periodic functions on $\mathbb{T}^1$, the fundamental theorem of calculus bounds $\lvert \varphi(x) - \int \varphi \rvert \le \int \lvert \varphi' \rvert$, giving $\Vert \varphi \Vert_{L^\infty} \le 2 \Vert \varphi \Vert_{W^{1,1}}$. Extend to all of $W^{1,1}(\mathbb{T}^1)$ by density (`TorusDensity`) and passing to an almost-everywhere convergent subsequence.

## Fidelity

Adapted to $\mathbb{T}^1$ from Brezis (2011), Theorem 8.8, printed p. 212 (for $L^\infty$ boundedness; continuous representatives are not bundled into this statement).

Vacuity check: holds for all $1 \le p \le \infty$ (`[Fact (1 ≤ p)]`); `MemLp (Torus.value u) ⊤` and `eLpNorm (Torus.value u) ⊤` are Mathlib's genuine $L^\infty$ essential supremum predicates.

No source prints the torus statement; it is a project lemma, derived from Theorem 8.8 by lifting $u$ to a periodic function on $\mathbb{R}$. The constant is weaker than Brezis's. In Theorem 8.8 the constant depends only on the length of the interval and not on $p$, while here the order of quantifiers is "for every $p$ there is a constant $C$", so $C$ may depend on $p$. This note proves only the $p$-dependent form and says nothing about a constant that is uniform in $p$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_embedding_dim_one`, in `AnalysisBase.Sobolev.TorusSobolevEmbedding`

```lean
AnalysisBase.Sobolev.torus_sobolev_embedding_dim_one {p : ENNReal} [Fact (1 ≤ p)] :
  ∃ C,
    0 < C ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.Torus.W1p 1 p)),
        MeasureTheory.MemLp ↑↑(AnalysisBase.Sobolev.Torus.value u) ⊤
            (AnalysisBase.Domains.torusMeasure 1) ∧
          MeasureTheory.eLpNorm ↑↑(AnalysisBase.Sobolev.Torus.value u) ⊤
              (AnalysisBase.Domains.torusMeasure 1) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖
```

**Proof record:** [[Torus-Sobolev-Embedding-One-Dimensional.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
