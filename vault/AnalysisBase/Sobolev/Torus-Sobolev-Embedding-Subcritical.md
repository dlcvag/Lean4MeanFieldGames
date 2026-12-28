---
type: "theorem"
title: "Subcritical Sobolev embedding on the torus"
summary: "For $1 \\le p < d$, $W^{1,p}(\\mathbb{T}^d)$ embeds continuously into $L^{p^*}(\\mathbb{T}^d)$ where $p^* = dp / (d - p)$."
tags: ["analysis", "sobolev-spaces", "torus", "embeddings"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $1 \le p < d$ (which forces $d \ge 2$ and $p < \infty$), with Sobolev conjugate exponent $p^* = \frac{d p}{d - p}$. Then there exists a constant $C > 0$ such that for every $u$ in the [[Torus-Sobolev-Space|torus Sobolev space]] $W^{1,p}(\mathbb{T}^d)$, the value of $u$ belongs to $L^{p^*}(\mathbb{T}^d)$ with respect to [[Torus-Measure|normalized Haar measure]] and satisfies
$$
\Vert u \Vert_{L^{p^*}(\mathbb{T}^d)} \le C \Vert u \Vert_{W^{1,p}(\mathbb{T}^d)}.
$$

## Why it matters

The subcritical Sobolev embedding provides the sharp integrability gain $W^{1,p}(\mathbb{T}^d) \hookrightarrow L^{p^*}(\mathbb{T}^d)$ needed for nonlinear PDEs and mean-field game a priori estimates on the torus.

## Proof idea

For a smooth periodic function $\varphi$, multiply its Euclidean lift by a smooth bump cutoff equal to $1$ on the unit cell, apply the $C^1$ Gagliardo–Nirenberg–Sobolev inequality on $\mathbb{R}^d$ (`gagliardo_nirenberg_sobolev_c1`), and cover the cutoff's support by finitely many integer translates of the unit cell to bound $\Vert \varphi \Vert_{L^{p^*}(\mathbb{T}^d)} \le C \Vert \varphi \Vert_{W^{1,p}(\mathbb{T}^d)}$. Extend from smooth periodic functions to all of $W^{1,p}(\mathbb{T}^d)$ by density (`TorusDensity`) and Fatou's lemma.

## Fidelity

Adapted to $\mathbb{T}^d$ from Brezis (2011), Theorem 9.9 and Corollary 9.10, printed pp. 278–281. The conclusion explicitly states both `MemLp` and the `eLpNorm` inequality against `ENNReal.ofReal C * ENNReal.ofReal ‖u‖`.

Vacuity check: since $1 \le p < d$ in `ℝ≥0∞`, $p$ is finite, $d \ge 2$, and $d - p > 0$ as a real number, so `d * p / (d - p)` in `ℝ≥0∞` equals the genuine finite Sobolev conjugate exponent $p^* \ge 1$ without truncated-subtraction or division-by-zero collapse.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical`, in `AnalysisBase.Sobolev.TorusSobolevEmbedding`

```lean
AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hpd : p < ↑d) :
  ∃ C,
    0 < C ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)),
        MeasureTheory.MemLp (↑↑(AnalysisBase.Sobolev.Torus.value u)) (↑d * p / (↑d - p))
            (AnalysisBase.Domains.torusMeasure d) ∧
          MeasureTheory.eLpNorm (↑↑(AnalysisBase.Sobolev.Torus.value u)) (↑d * p / (↑d - p))
              (AnalysisBase.Domains.torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖
```

**Proof record:** [[Torus-Sobolev-Embedding-Subcritical.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
