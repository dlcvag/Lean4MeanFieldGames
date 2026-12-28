---
type: "theorem"
title: "Morrey's theorem on $W^{1,p}(\\mathbb R^N)$ for $p>N$"
summary: "For p > N, every u in W^{1,p} of the whole space equals almost everywhere a bounded function, with sup bound C‖u‖_{W^{1,p}}, that is Hölder continuous of exponent 1 − N/p with constant C‖∇u‖_p (Lipschitz for p = ∞)."
tags: ["analysis", "sobolev-spaces", "embeddings", "whole-space", "holder"]
aliases: ["Theorem 9.12 of Brezis", "Morrey's theorem"]
lean: ["AnalysisBase.Sobolev.w1p_holderWith_ae_eq_value_wholeSpace", "AnalysisBase.Sobolev.w1p_exists_bound_ae_eq_value_wholeSpace", "AnalysisBase.Sobolev.w1p_exists_lipschitz_ae_eq_value_wholeSpace"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisSobolevWholeSpace"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space of dimension $N$ with an additive Haar
measure $\mu$ (Brezis's case is $E=\mathbb R^N$ with Lebesgue measure), and let $N\lt p\lt \infty$.
Put $\alpha=1-N/p$. For every $u\in W^{1,p}(E)$ ([[Sobolev-Spaces-Open-Sets]]) there is a function
$g:E\to\mathbb R$ with $g=u$ almost everywhere and
$$|g(x)-g(y)|\le C\,\|\nabla u\|_{L^p(E)}\,|x-y|^\alpha\qquad\text{for all }x,y\in E,$$
where $C=C(p,N,\mu)$ is the explicit constant of the Lean statement. This is inequality (25) of
the theorem, in the form of Remark 11: $u$ has a Hölder continuous representative.

Moreover (inequality (24)), for $N\lt p\lt\infty$ there is $C$ such that every $u\in W^{1,p}(E)$ has a representative $g$ with
$\sup|g|\le C\|u\|_{W^{1,p}(E)}$, and for $p=\infty$ every $u\in W^{1,\infty}(E)$ equals almost
everywhere a function $g$ with $|g(x)-g(y)|\le C\|\nabla u\|_{L^\infty}|x-y|$ ($\alpha=1$).

## Why it matters

It is the Sobolev embedding in the supercritical range $p>N$. Through an extension operator it gives
the continuity of $W^{1,p}(\Omega)$ functions on a domain (Brezis, Corollary 9.14), the
compactness $W^{1,p}\subset C(\overline\Omega)$ of Theorem 9.16, and the meaning of boundary values
in Theorem 9.17. It complements the $C^1$ form [[Morrey-Inequality-C1]].

## Proof idea

Brezis proves (25) for $u\in C^1_c(\mathbb R^N)$ by integrating the fundamental theorem of calculus
along rays inside a cube $Q$ of side $r=2|x-y|$ containing $x,y$, applying Hölder's inequality to get
$|\bar u-u(x)|\le \frac{r^{1-N/p}}{1-N/p}\|\nabla u\|_{L^p(Q)}$ for the mean $\bar u$ of $u$ on $Q$,
and subtracting the two estimates. A general $u$ is approached by $C^1_c$ functions converging in
$W^{1,p}$ and almost everywhere. The Lean statement is TauCeti's `W1p.exists_holderWith_ae_eq_value`.

## Fidelity

Source: Brezis (2011), Section 9.3, Theorem 9.12 (Morrey), printed p. 282, proof pp. 282–283, and
Remark 11. Differences:

- **Setting.** Any finite-dimensional real inner product space with any Haar measure, not only
  $\mathbb R^N$ with Lebesgue measure.
- **Range of $p$.** Brezis says $p>N$. The Hölder theorem with its explicit constant is stated for
  $N<p<\infty$ (it takes $p$ in `ℝ≥0`); the case $p=\infty$ is the separate Lean theorem
  `w1p_exists_lipschitz_ae_eq_value_wholeSpace`, with an unspecified constant $C$ depending only on
  $E$ and $\mu$, derived from TauCeti's local Morrey estimate
  (`w1p_exists_dist_preciseRepresentative_le` for $\Omega=E$) through the precise representative.
- **Inequality (24).** `w1p_exists_bound_ae_eq_value_wholeSpace` states, for $N<p<\infty$, that
  there is $C$ and a representative $g$ with $|g(x)|\le C\|u\|_{W^{1,p}}$ for every $x$, which
  gives $\|u\|_{L^\infty}\le C\|u\|_{W^{1,p}}$; it is proved from the operator norm of
  TauCeti's `morreyEmbedding` into the Hölder space, whose norm dominates the supremum norm.
  Brezis's (24) at $p=\infty$ is the trivial $W^{1,\infty}\subset L^\infty$ and is not a target.
- **Form of (25).** Brezis writes "for a.e. $x,y$"; Lean says that there is a representative $g$ for
  which the estimate holds for **every** $x,y$, which is Remark 11's reading and stronger and
  implies the a.e. form. It is equivalent to Brezis's a.e. form together with the existence of a
  continuous representative, since a function satisfying the estimate a.e. extends from a dense
  set.
- **Constant.** Lean's constant is explicit:
  $\frac{2^{N+1}}{N\mu(B_1)}\Bigl(\frac{N\mu(B_1)(p-1)}{p-N}\Bigr)^{1-1/p}2^{1-N/p}$, multiplied
  by $\|\nabla u\|_p$. Brezis only asserts that $C$ depends on $p$ and $N$.
- **Gradient norm.** `‖TauCeti.W1p.gradient u‖₊` is the $L^p$ norm of the Euclidean length of the
  weak gradient, as in Brezis.

The Lean statement is `AnalysisBase.Sobolev.exists_holderWith_ae_eq_value`, restated in the module
`AnalysisBase.Sobolev.BrezisCrosswalk` under a name that doesn't clash with the interface's.

**Junk values and vacuity.** The Hölder exponent $1-N/p$ is positive because $N<p$ (in `ℝ≥0`
the subtraction `1 - N/p` is truncated, but $N/p<1$ so nothing is truncated). The constant has
`p - N` in a denominator, nonzero since $p>N$. The statement is satisfiable and not trivial:
for $u=0$ it says $g=0$ works, and for a nonzero $u$ it gives a genuine Hölder bound.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisSobolevWholeSpace`

**Lean:** `AnalysisBase.Sobolev.w1p_holderWith_ae_eq_value_wholeSpace`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

```lean
AnalysisBase.Sobolev.w1p_holderWith_ae_eq_value_wholeSpace.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {p : NNReal} [Fact (1 ≤ ↑p)]
  (hp : ↑(Module.finrank ℝ E) < p) (u : ↥(AnalysisBase.Sobolev.W1p mu ⊤ ↑p)) :
  ∃ g,
    HolderWith
        ((2 ^ (Module.finrank ℝ E + 1) / (↑(Module.finrank ℝ E) * mu.real (Metric.ball 0 1)) *
                (↑(Module.finrank ℝ E) * mu.real (Metric.ball 0 1) * (↑p - 1) /
                    (↑p - ↑(Module.finrank ℝ E))) ^
                  (1 - 1 / ↑p) *
              2 ^ (1 - ↑(Module.finrank ℝ E) / ↑p)).toNNReal *
          ‖TauCeti.W1p.gradient u‖₊)
        (1 - ↑(Module.finrank ℝ E) / p) g ∧
      ↑↑(TauCeti.W1p.value u) =ᵐ[mu] g
```

**Proof record:** [[Morrey-Inequality-Whole-Space.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
