---
type: "theorem"
title: "Critical and supercritical Sobolev embedding on the torus"
summary: "For $d \\ge 2$ and $d \\le p \\le \\infty$, $W^{1,p}(\\mathbb{T}^d)$ embeds continuously into every finite $L^r(\\mathbb{T}^d)$ with $r \\ge 1$, and into $L^\\infty(\\mathbb{T}^d)$ when $p > d$."
tags: ["analysis", "sobolev-spaces", "torus", "embeddings", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \ge 2$, $d \le p \le \infty$, and $1 \le r \le \infty$. Assume $r < \infty$ or $p > d$. There exists a constant $C = C(d,p,r) > 0$ such that for every $u$ in the [[Torus-Sobolev-Space|torus Sobolev space]] $W^{1,p}(\mathbb{T}^d)$, its value belongs to $L^r(\mathbb{T}^d)$ with respect to [[Torus-Measure|normalized Haar measure]] and satisfies
$$
\Vert u \Vert_{L^r(\mathbb{T}^d)} \le C \Vert u \Vert_{W^{1,p}(\mathbb{T}^d)}.
$$

## Why it matters

At the critical exponent $p = d$, the Sobolev norm controls all finite $L^r$ norms. In the supercritical range $d < p \le \infty$, it also controls the essential supremum.

## Proof idea

For finite $r$, choose $s = \max(r, d + 1)$ and the subcritical exponent $q_0 = d s / (d + s) \in [1,d)$, so that $q_0^* = s \ge r$. The inclusion `monoExponent` lowers $u$ to $W^{1,q_0}(\mathbb{T}^d)$, where `torus_sobolev_embedding_subcritical_le` gives the bound.

For $r = \infty$ and $d < p < \infty$, lift a smooth torus function periodically to $\mathbb{R}^d$ and multiply it by a smooth compactly supported cutoff equal to one on the unit cell. Cover the cutoff's support by finitely many lattice translates of the cell. The product rule and periodicity bound the Euclidean $L^p$ norms of the product and its derivative by the torus Sobolev norm times a fixed constant. [[Morrey-Inequality-C1|Morrey's inequality for $C^1$ functions]] bounds the supremum of the product, hence the essential supremum on the torus. Smooth density in $W^{1,p}$ extends the bound to all Sobolev functions.

For $r=p=\infty$, use the contractive inclusion into $W^{1,d+1}(\mathbb{T}^d)$ and apply the endpoint bound with input exponent $d+1$. The inclusion preserves the value almost everywhere.

## Fidelity

The torus statement is a project lemma with no printed source. Brezis (2011), Corollary 9.11 (printed pp. 281–282), gives the critical embedding on $\mathbb{R}^N$ for finite target exponents at least $N$. The torus estimate includes the lower target exponents because its measure is a probability measure. The endpoint $r = \infty$ for $p > d$ is the torus form of the continuous embedding in Theorem 9.12 (printed pp. 282–283), which proves the Euclidean embedding and a Hölder estimate. Corollary 9.14 (printed pp. 284–285) gives the corresponding domain estimates by applying a Sobolev extension operator. The Lean conclusion gives the norm bound on $\mathbb{T}^d$ and covers $d \ge 2$. The case $d = 1$ is covered by [[Torus-Sobolev-Embedding-One-Dimensional]].

The density argument in Brezis's proof applies for finite $p$. At $p = \infty$, the $L^\infty$ bound on $\mathbb{R}^N$ follows from the definition of the Sobolev norm. The torus proof uses the finite measure to pass to $W^{1,d+1}$, where smooth density is available.

At $p = d \ge 2$, the $L^\infty$ embedding fails. The function $\log\log(1/|x|)$ near the origin, cut off in a torus coordinate cell and periodized, is in $W^{1,d}(\mathbb{T}^d)$ and is essentially unbounded. Its radial derivative contributes a finite integral proportional to $\int_0^\varepsilon (t(\log(1/t))^d)^{-1}\,dt$. This is a variant of Brezis's logarithmic-power example in Chapter 9, Remark 16 (printed pp. 286–287).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim`, in `AnalysisBase.Sobolev.TorusSobolevEmbedding`

```lean
AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim {d : ℕ} (hd : 2 ≤ d) {p r : ENNReal}
  [Fact (1 ≤ p)] (hdp : ↑d ≤ p) (hr : 1 ≤ r) (hr_top : r ≠ ⊤ ∨ ↑d < p) :
  ∃ C,
    0 < C ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)),
        MeasureTheory.MemLp (↑↑(AnalysisBase.Sobolev.Torus.value u)) r
            (AnalysisBase.Domains.torusMeasure d) ∧
          MeasureTheory.eLpNorm (↑↑(AnalysisBase.Sobolev.Torus.value u)) r
              (AnalysisBase.Domains.torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖
```

**Proof record:** [[Torus-Sobolev-Embedding-Critical-Supercritical.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
