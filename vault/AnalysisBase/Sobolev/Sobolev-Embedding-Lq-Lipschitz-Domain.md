---
type: "theorem"
title: "Sobolev embeddings $W^{1,p}(\\Omega)\\subset L^q(\\Omega)$, $q<\\infty$, on a bounded Lipschitz domain"
summary: "On a bounded open set with Lipschitz boundary, for 1 ≤ p < ∞ and finite q with 1/p ≤ 1/q + 1/N, W^{1,p}(Ω) embeds continuously in L^q(Ω): all of Brezis's Corollary 9.14 except the case p > N with q = ∞ and the Hölder estimate."
tags: ["analysis", "sobolev-spaces", "embeddings", "lipschitz-domains"]
aliases: ["Corollary 9.14 of Brezis (L^q cases)"]
lean: ["AnalysisBase.Sobolev.exists_eLpNorm_value_le_enorm"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisLipschitzEmbedding"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{N}$, $N=n+1$, be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]), let $1\le p\lt \infty$ and let $1\le q\lt \infty$ satisfy
$$\frac1p\le\frac1q+\frac1N .$$
There is a finite constant $C=C(\Omega,p,q)$ such that every $u\in W^{1,p}(\Omega)$
([[Sobolev-Spaces-Open-Sets]]) obeys
$$\|u\|_{L^q(\Omega)}\le C\,\|u\|_{W^{1,p}(\Omega)} .$$
So $W^{1,p}(\Omega)\subset L^{q}(\Omega)$ continuously for $q\le p^\star$ when $p\lt N$ (where
$1/p^\star=1/p-1/N$), for every finite $q$ when $p=N$, and for every finite $q$ when $p>N$.

## Why it matters

It is the form of the Sobolev embedding that is used on domains, as in the variational treatment of
elliptic problems, and it is the basis of the compactness theorem of Rellich–Kondrachov
([[Lipschitz-Domain-Rellich]]). It extends the case $q=p^\star$ of [[Lipschitz-Domain-Sobolev-Embedding]]
to the whole range of Brezis's Corollary 9.14 with finite $q$.

## Proof idea

As in Brezis, extend $u$ to $\mathbb R^N$ with the extension operator of Theorem 9.7
([[Lipschitz-Domain-Extension]]), here into $W^{1,p}_0$ of a larger bounded open set, and apply the
whole-space Sobolev inequality ([[Gagliardo-Nirenberg-Sobolev-Whole-Space]]). Since $\Omega$ is
bounded the exponent may be lowered by Hölder's inequality, which gives every $q$ below $p^\star$,
and which reduces the cases $p\ge N$ to $p$ slightly below $N$. The one-dimensional case ($N=1$)
is proved directly, since then $p\ge N$ always.

## Fidelity

Source: Brezis (2011), Section 9.3, Corollary 9.14, printed p. 284. Differences:

- **Domain.** Bounded open sets with Lipschitz boundary, which contain Brezis's bounded open sets
  of class $C^1$. Brezis also allows unbounded sets with bounded boundary and the half-space; they
  are not covered here.
- **Range of $p$.** $1\le p<\infty$. Brezis's statement is for $1\le p\le\infty$ but at $p=\infty$
  the embedding into $L^q(\Omega)$ for bounded $\Omega$ is the trivial inclusion $L^\infty\subset L^q$,
  not covered here.
- **Range of $q$.** Only $q<\infty$. The case $p>N$, $q=\infty$ and the Hölder estimate
  $|u(x)-u(y)|\le C\|u\|_{W^{1,p}}|x-y|^\alpha$ with $\alpha=1-N/p$ are the Lean statements
  `exists_eLpNorm_top_le_of_hasLipschitzBoundary` and
  `exists_holder_ae_eq_value_of_hasLipschitzBoundary`, which belong to
  [[Lipschitz-Domain-Morrey]]. The case $p<N$ with $q=p^\star$ is also
  [[Lipschitz-Domain-Sobolev-Embedding]]; this statement contains it.
- **Exponents.** Brezis's three cases are expressed by the single condition $1/p\le1/q+1/N$ on
  finite $q\ge1$. It contains all $q\in[1,p^\star]$ when $p<N$, and every finite $q\ge1$ when
  $p\ge N$. It also contains $q<p$ (Brezis's cases need $q\ge p$ for $p=N$ but the inclusion
  is true for bounded sets), so the Lean statement is slightly more general.
- **Norm.** $\|u\|_{W^{1,p}}$ is TauCeti's norm of the jet $(u,\nabla u)$ with the Euclidean norm on
  $\mathbb R\times\mathbb R^N$, equivalent to Brezis's $\|u\|_p+\sum_i\|\partial_iu\|_p$. The
  constant $C\ne\infty$ is in `ℝ≥0∞` with the extended norm `‖u‖ₑ`, equivalent to a real constant.
- **Dependence of $C$.** Brezis says $C$ depends on $\Omega$, $p$ and $N$; Lean only claims
  existence of $C$.

**Junk values and vacuity.** The left side is an `eLpNorm` of the value of $u$ on $\Omega$, which
may be infinite; the statement says it is at most $C\|u\|_e$ with $C\ne\infty$, and $\|u\|_e<\infty$,
so it asserts membership in $L^q$. The hypotheses are satisfiable (the unit ball, $p=q=2$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisLipschitzEmbedding`

**Lean:** `AnalysisBase.Sobolev.exists_eLpNorm_value_le_enorm`, in `AnalysisBase.Sobolev.LipschitzPoincareEmbedding`

```lean
AnalysisBase.Sobolev.exists_eLpNorm_value_le_enorm {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p q : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
  (hq1 : 1 ≤ q) (hq : q ≠ ⊤) (hpq : p⁻¹ ≤ q⁻¹ + (↑(n + 1))⁻¹) :
  ∃ C,
    C ≠ ⊤ ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
        MeasureTheory.eLpNorm (↑↑(TauCeti.W1p.value u)) q (MeasureTheory.volume.restrict ↑Ω) ≤
          C * ‖u‖ₑ
```

**Proof record:** [[Sobolev-Embedding-Lq-Lipschitz-Domain.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
