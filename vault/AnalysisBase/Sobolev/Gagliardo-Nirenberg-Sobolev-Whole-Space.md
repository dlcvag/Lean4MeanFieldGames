---
type: "theorem"
title: "Sobolev–Gagliardo–Nirenberg inequality on $W^{1,p}(\\mathbb R^N)$"
summary: "For 1 ≤ p < N and 1/p⋆ = 1/p − 1/N, every u in W^{1,p} of the whole space satisfies ‖u‖_{p⋆} ≤ C‖∇u‖_p, with C depending only on p and N."
tags: ["analysis", "sobolev-spaces", "embeddings", "whole-space"]
aliases: ["Theorem 9.9 of Brezis", "Sobolev-Gagliardo-Nirenberg theorem"]
lean: ["AnalysisBase.Sobolev.w1p_eLpNorm_le_gradient_wholeSpace"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisSobolevWholeSpace"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space of dimension $N$ with an additive Haar
measure $\mu$ (for $E=\mathbb R^N$ and Lebesgue measure this is Brezis's setting), let
$1\le p\lt N$ and let $p^\star\in[1,\infty)$ satisfy
$$\frac1{p^\star}=\frac1p-\frac1N .$$
There is a constant $C=C(p,N)\lt \infty$ (depending also on $\mu$) such that every
$u\in W^{1,p}(E)$ obeys
$$\|u\|_{L^{p^\star}(E)}\le C\,\|\nabla u\|_{L^p(E)},$$
where $\nabla u$ is the weak gradient and $\|\nabla u\|_{L^p}$ is the $L^p$ norm of its Euclidean
length. In particular $W^{1,p}(E)\subseteq L^{p^\star}(E)$. The Sobolev space is that of
[[Sobolev-Spaces-Open-Sets]], taken on the whole space.

## Why it matters

It is the basic Sobolev embedding, from which Brezis deduces the case $p=N$ (Corollary 9.11), the
higher-order embeddings (Corollary 9.13), the embeddings on domains through an extension operator
(Corollary 9.14), and the compactness of Rellich–Kondrachov. It extends the $C^1$ form
[[Gagliardo-Nirenberg-Sobolev-C1]] to the whole of $W^{1,p}$.

## Proof idea

Brezis proves the case $p=1$ for $u\in C^1_c(\mathbb R^N)$ by the Gagliardo–Nirenberg
product-of-slices estimate, deduces the case $1<p<N$ by applying it to $|u|^{t}$ with
$t=p^\star(N-1)/N$, and extends to $W^{1,p}(\mathbb R^N)$ by density of $C^1_c$. The Lean statement
is TauCeti's `W1p.eLpNorm_value_le_mul_enorm_gradient`, whose constant is Mathlib's
`SNormLESNormFDerivOfEqConst` (from Mathlib's proof of the $C^1_c$ case) and whose extension to
$W^{1,p}$ goes through the density of $C^\infty_c$ in the whole-space $W^{1,p}$ and the fact that
$W^{1,p}(E)=W^{1,p}_0(E)$.

## Fidelity

Source: Brezis (2011), Section 9.3, Theorem 9.9, printed p. 278, proof pp. 279–281. Differences:

- **Setting.** $E$ is any finite-dimensional real inner product space with any additive Haar
  measure, not only $\mathbb R^N$ with Lebesgue measure. This contains Brezis's case
  ($E=$ `EuclideanSpace ℝ (Fin N)`, `volume`) and the constant depends on $\mu$ too, which Brezis
  doesn't need to say since $\mu$ is fixed.
- **Exponents.** The hypotheses are `pstar ≠ ⊤` and `pstar⁻¹ + N⁻¹ = p⁻¹` in `ℝ≥0∞`, with
  `1 ≤ p`. They force $p<N$ and $p^\star<\infty$, so they are exactly Brezis's $1\le p<N$ with
  $p^\star$ its Sobolev exponent; in particular they are never satisfied unless $N\ge2$.
- **Constant.** Lean states the inequality with Mathlib's explicit constant
  $C(p,\mu)$ (`SNormLESNormFDerivOfEqConst ℝ μ p.toReal`), which is finite, so the inequality also
  says $u\in L^{p^\star}$. Brezis only says $C=C(p,N)$.
- **The inclusion $W^{1,p}\subseteq L^{p^\star}$ "with continuous injection".** The Lean statement
  is the inequality (17) only. The inclusion follows (with $\|u\|_{p^\star}\le C\|\nabla u\|_p\le
  C\|u\|_{W^{1,p}}$, since the gradient is one component of the jet norm), but is not a separate
  target.
- **Norms in the statement.** The left side is `eLpNorm` of a representative of the value, for $\mu$.
  The right side is the extended norm of the gradient in the $L^p$ space of vector fields, which
  is $\|\,|\nabla u|\,\|_{L^p}$, as in Brezis.
- **Values.** `TauCeti.W1p.value u` is an almost-everywhere class; the inequality is about
  its `eLpNorm`, which is independent of the representative.

The Lean statement is `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_wholeSpace`, restated in the
module `AnalysisBase.Sobolev.BrezisCrosswalk` under a name that doesn't clash with the interface's.

**Junk values and vacuity.** The gradient and value are components of an element of the Sobolev
space, so there is no `fderiv` or integral junk. The hypotheses are satisfiable, for example
$E=\mathbb R^3$, $p=2$, $p^\star=6$, and the conclusion has content: the right side is not
infinite for $u\in W^{1,p}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisSobolevWholeSpace`

**Lean:** `AnalysisBase.Sobolev.w1p_eLpNorm_le_gradient_wholeSpace`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

```lean
AnalysisBase.Sobolev.w1p_eLpNorm_le_gradient_wholeSpace.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {p pstar : ENNReal} [Fact (1 ≤ p)]
  (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (↑(Module.finrank ℝ E))⁻¹ = p⁻¹)
  (u : ↥(AnalysisBase.Sobolev.W1p mu ⊤ p)) :
  MeasureTheory.eLpNorm (↑↑(TauCeti.W1p.value u)) pstar mu ≤
    ↑(MeasureTheory.SNormLESNormFDerivOfEqConst ℝ mu p.toReal) * ‖TauCeti.W1p.gradient u‖ₑ
```

**Proof record:** [[Gagliardo-Nirenberg-Sobolev-Whole-Space.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
