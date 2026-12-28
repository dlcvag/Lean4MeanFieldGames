---
type: "theorem"
title: "Subcritical Sobolev embedding on the torus for $1 \\le r \\le p^*$"
summary: "For $1 \\le p < d$ and every $1 \\le r \\le p^* = dp / (d - p)$, $W^{1,p}(\\mathbb{T}^d)$ embeds continuously into $L^r(\\mathbb{T}^d)$."
tags: ["analysis", "sobolev-spaces", "torus", "embeddings"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical_le"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $1 \le p < d$, and let $1 \le r \le \frac{d p}{d - p}$. Then there exists a constant $C > 0$ such that for every $u$ in the [[Torus-Sobolev-Space|torus Sobolev space]] $W^{1,p}(\mathbb{T}^d)$, the value of $u$ belongs to $L^r(\mathbb{T}^d)$ with respect to [[Torus-Measure|normalized Haar measure]] and satisfies
$$
\Vert u \Vert_{L^r(\mathbb{T}^d)} \le C \Vert u \Vert_{W^{1,p}(\mathbb{T}^d)}.
$$

## Why it matters

Supplies the full subcritical embedding range $W^{1,p}(\mathbb{T}^d) \hookrightarrow L^r(\mathbb{T}^d)$ for all $1 \le r \le p^*$, convenient for pairing with lower-order nonlinearities and interpolation.

## Proof idea

Combine `torus_sobolev_embedding_subcritical` at exponent $p^*$ with Hölder's monotonicity of $L^r$ norms on the probability space $(\mathbb{T}^d, \mathrm{torusMeasure}\ d)$.

## Fidelity

Adapted to $\mathbb{T}^d$ from Brezis (2011), Corollary 9.10 and Corollary 9.14, printed pp. 281 and 284.

Vacuity check: as in `torus_sobolev_embedding_subcritical`, `d * p / (d - p)` is the genuine finite Sobolev conjugate exponent $p^* \ge 1$, and `1 ≤ r ≤ p*` is non-empty and finite.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical_le`, in `AnalysisBase.Sobolev.TorusSobolevEmbedding`

```lean
AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical_le {d : ℕ} {p r : ENNReal} [Fact (1 ≤ p)]
  (hpd : p < ↑d) (hr : 1 ≤ r) (hr_le : r ≤ ↑d * p / (↑d - p)) :
  ∃ C,
    0 < C ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)),
        MeasureTheory.MemLp (↑↑(AnalysisBase.Sobolev.Torus.value u)) r
            (AnalysisBase.Domains.torusMeasure d) ∧
          MeasureTheory.eLpNorm (↑↑(AnalysisBase.Sobolev.Torus.value u)) r
              (AnalysisBase.Domains.torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖
```

**Proof record:** [[Torus-Sobolev-Embedding-Subcritical-Le.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
