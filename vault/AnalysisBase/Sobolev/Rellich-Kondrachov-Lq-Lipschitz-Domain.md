---
type: "theorem"
title: "Rellich–Kondrachov compactness $W^{1,p}(\\Omega)\\to L^q(\\Omega)$, $q<\\infty$, on a bounded Lipschitz domain"
summary: "On a bounded open set with Lipschitz boundary, for 1 ≤ p < ∞ and finite q with 1/p < 1/q + 1/N, the inclusion of W^{1,p}(Ω) in L^q(Ω) is a compact operator: Brezis's Theorem 9.16 for p < N and q < p⋆, for p = N and every finite q, and for p > N and every finite q."
tags: ["analysis", "sobolev-spaces", "compactness", "rellich-kondrachov", "lipschitz-domains"]
aliases: ["Theorem 9.16 of Brezis (L^q cases)", "Rellich-Kondrachov theorem"]
lean: ["AnalysisBase.Sobolev.exists_isCompactOperator_value_lp"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisRellich"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^N$ be a bounded open set with Lipschitz boundary ([[Lipschitz-Boundary]]),
$1\le p\lt\infty$ and $1\le q\lt\infty$ with
$$\frac1p\lt\frac1q+\frac1N .$$
Then the map $W^{1,p}(\Omega)\to L^q(\Omega)$ ([[Sobolev-Spaces-Open-Sets]]) sending $u$ to its class
is a compact operator: it maps bounded sets to relatively compact sets. The condition says
$q\lt p^\star=Np/(N-p)$ if $p\lt N$, and holds for every finite $q$ if $p\ge N$.

## Why it matters

Compactness of the Sobolev embedding is the engine of the direct method in the calculus of
variations and of the spectral theory of elliptic operators on bounded domains: it turns weak
convergence in $W^{1,p}$ into strong convergence in $L^q$, and it proves the Poincaré inequality on
connected domains.

## Proof idea

The Lean proof starts from compactness into $L^p$. For $q\le p$ the map is the compact map $W^{1,p}\to L^p$ followed by the inclusion
$L^p\subseteq L^q$ of the finite measure space. For $q\gt p$ one chooses $r\gt q$ with
$1/p\le 1/r+1/N$, so that $W^{1,p}\to L^r$ is bounded ([[Sobolev-Embedding-Lq-Lipschitz-Domain]]);
a bounded sequence has a subsequence converging in $L^p$ (compactness of $W^{1,p}\to L^p$,
[[Lipschitz-Domain-Rellich]]) and bounded in $L^r$, hence converging in $L^q$ by the
interpolation inequality $\|f\|_q\le\|f\|_p^{1-\theta}\|f\|_r^{\theta}$. In Lean the sequence
argument is packaged as `AnalysisBase.Lp.isCompactOperator_lp_of_intermediate`, which uses
Lyapunov's inequality (`AnalysisBase.Lp.eLpNorm_lyapunov`) through
`AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le`.

Brezis extends the unit ball of $W^{1,p}(\Omega)$ to $\mathbb R^N$, estimates translations by
$\|\tau_hf-f\|_p\le|h|\,\|\nabla f\|_p$ (Proposition 9.3), interpolates this between $L^p$ and
$L^{p^\star}$, and applies the Kolmogorov–Riesz criterion (Theorem 4.26).

## Fidelity

Source: Brezis (2011), Section 9.3, Theorem 9.16, printed p. 285, proof pp. 285–286. Differences:

- **Departure from Brezis's proof.** Both proofs interpolate between $L^p$ and a larger exponent.
  Brezis interpolates the estimate on translations and applies the Kolmogorov–Riesz criterion in
  $L^q(\mathbb R^N)$. Lean takes the compactness into $L^p(\Omega)$ from [[Lipschitz-Domain-Rellich]] and
  interpolates the convergence of a sequence, with no extension or translations in this step.

- **Domain.** Bounded open sets with Lipschitz boundary (`HasLipschitzBoundary`), in place of Brezis's
  bounded open sets of class $C^1$. Every $C^1$ bounded set has a Lipschitz boundary, so this is a
  generalization.
- **Exponents covered.** The finite $q$ with $1/p\lt 1/q+1/N$. For $p\lt N$ this is $q\in[1,p^\star)$,
  for $p=N$ it is $q\in[1,\infty)$ (Brezis prints $q\in[p,+\infty)$; the smaller $q$ follow from the inclusion $L^p\subseteq L^q$), and
  for $p\gt N$ every finite $q$. Not covered here: the case $p>N$ with the target $C(\overline\Omega)$,
  which is the compact embedding into $L^\infty$ proved in [[Lipschitz-Domain-Compact-Embedding-Linfty]]; and $p=\infty$, which belongs to Brezis's case $p>N$.
- **Form of compactness.** Brezis says that the injection is compact. The Lean statement gives a bounded operator $T$ into $L^q$ with
  $Tu=u$ almost everywhere and asserts `IsCompactOperator T`, which means the same:
  bounded sets have relatively compact image.
- **Dimension.** The domain is a subset of $\mathbb R^{n+1}$ with $N=n+1\ge1$.

**Junk values and vacuity.** The hypotheses are satisfiable (a ball, $p=q=2$, $N=3$). The conclusion
is not trivial: the operator has infinite-dimensional domain and range.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisRellich`

**Lean:** `AnalysisBase.Sobolev.exists_isCompactOperator_value_lp`, in `AnalysisBase.Sobolev.BrezisRellich`

```lean
AnalysisBase.Sobolev.exists_isCompactOperator_value_lp {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hpq : p⁻¹ < q⁻¹ + (↑(n + 1))⁻¹) :
  ∃ T,
    IsCompactOperator ⇑T ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
        ↑↑(T u) =ᵐ[MeasureTheory.volume.restrict ↑Ω] ↑↑(TauCeti.W1p.value u)
```

**Proof record:** [[Rellich-Kondrachov-Lq-Lipschitz-Domain.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
