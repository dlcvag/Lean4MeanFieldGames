---
type: "theorem"
title: "Exponent monotonicity of torus Sobolev spaces"
summary: "For $1 \\le q \\le p \\le \\infty$, every element of $W^{1,p}(\\mathbb{T}^d)$ embeds contractively into $W^{1,q}(\\mathbb{T}^d)$ with the same value and weak gradient almost everywhere."
tags: ["analysis", "sobolev-spaces", "torus", "embeddings", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_mono_exponent"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $1 \le q \le p \le \infty$. For every $u$ in the [[Torus-Sobolev-Space|torus Sobolev space]] $W^{1,p}(\mathbb{T}^d)$, there exists $v \in W^{1,q}(\mathbb{T}^d)$ such that $\Vert v \Vert \le \Vert u \Vert$, the values of $v$ and $u$ agree almost everywhere with respect to [[Torus-Measure|normalized Haar measure]] on $\mathbb{T}^d$, and for every coordinate $i \in \{1, \dots, d\}$, the $i$-th weak gradient components of $v$ and $u$ agree almost everywhere on $\mathbb{T}^d$.

## Why it matters

Lowering the Sobolev exponent on the probability space $\mathbb{T}^d$ is used repeatedly to pass from $W^{1,p}(\mathbb{T}^d)$ ($p \ge d$) to subcritical spaces $W^{1,p'}(\mathbb{T}^d)$ ($1 \le p' < d$) and to compare norms across exponents.

## Proof idea

Since `torusMeasure d` is a probability measure, Hölder's inequality (`eLpNorm_le_eLpNorm_of_exponent_le`) embeds $L^p(\mathbb{T}^d)$ contractively into $L^q(\mathbb{T}^d)$, preserving almost-everywhere representatives and weak-derivative pairings; this yields the contractive linear map `monoExponent`.

## Fidelity

A project lemma with no printed source: the inclusion $W^{1,p} \subset W^{1,q}$ for $q \le p$ is not printed in Brezis Chapter 9 (printed p. 264, where it was cited, has only Remark 2 on $C^1(\bar\Omega) \subset W^{1,p}$ for bounded $\Omega$). It is true because $\mathbb{T}^d$ has total Haar measure $1$, so the $L^q$ norm is at most the $L^p$ norm, applied to $u$ and to each weak partial derivative; hence the embedding constant is $1$.

Vacuity check: holds for all $d \in \mathbb{N}$ and all $1 \le q \le p \le \infty$ (including $p = \infty$); `W1p d p` is inhabited by $0$ and smooth periodic functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_mono_exponent`, in `AnalysisBase.Sobolev.TorusSobolevEmbedding`

```lean
AnalysisBase.Sobolev.torus_sobolev_mono_exponent {d : ℕ} {p q : ENNReal} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] (hqp : q ≤ p) (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) :
  ∃ v,
    ‖v‖ ≤ ‖u‖ ∧
      ↑↑(AnalysisBase.Sobolev.Torus.value v) =ᵐ[AnalysisBase.Domains.torusMeasure d]
          ↑↑(AnalysisBase.Sobolev.Torus.value u) ∧
        ∀ (i : Fin d),
          ↑↑((AnalysisBase.Sobolev.Torus.gradient i) v) =ᵐ[AnalysisBase.Domains.torusMeasure d]
            ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u)
```

**Proof record:** [[Torus-Sobolev-Exponent-Monotonicity.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
