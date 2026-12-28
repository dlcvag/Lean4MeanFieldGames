---
type: "theorem"
title: "Dominated almost-everywhere convergent subsequence of an $L^p$-convergent sequence"
summary: "Every sequence converging in $L^p(\\mu)$ ($1 \\le p \\le \\infty$) admits a subsequence converging almost everywhere and dominated in absolute value by a single function in $L^p(\\mu)$."
tags: ["analysis", "lp-spaces", "measure-theory", "convergence"]
aliases: []
lean: ["AnalysisBase.Lp.lp_limit_dominated_ae_subsequence"]
challenge: "Challenges.AnalysisBase.Lp.ConvergenceTheorems"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $1 \le p \le \infty$, let $(f_n)_{n \in \mathbb{N}}$ be a sequence in $L^p(\alpha, \mu)$, and let $f_0 \in L^p(\alpha, \mu)$ satisfy
$$
\Vert f_n - f_0 \Vert_{L^p(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$
Then there exist a strictly increasing map $\varphi : \mathbb{N} \to \mathbb{N}$ and a function $h \in L^p(\alpha, \mu)$ such that:

1. $f_{\varphi(k)}(x) \to f_0(x)$ as $k \to \infty$ for $\mu$-almost every $x \in \alpha$;
2. for every $k \in \mathbb{N}$, $\lvert f_{\varphi(k)}(x) \rvert \le h(x)$ for $\mu$-almost every $x \in \alpha$.

## Why it matters

This partial converse to dominated convergence lets one extract almost-everywhere convergent subsequences with a common $L^p$ majorant whenever strong $L^p$ convergence holds, which is repeatedly used to pass to the limit in nonlinear terms.

## Proof idea

Choose a strictly increasing subsequence $\varphi$ such that $\Vert f_{\varphi(k)} - f_0 \Vert_{L^p(\mu)} \le 2^{-k}$ for all $k$. Viewing $d_k = \lvert f_{\varphi(k)} - f_0 \rvert$ as elements of `Lp ℝ p μ`, the series $\sum_{k=0}^\infty d_k$ converges absolutely in `Lp ℝ p μ` to some $G \in L^p(\mu)$, and hence converges pointwise almost everywhere (`Lp.hasSum_coeFn_tsum`). Therefore $d_k \to 0$ almost everywhere and $\lvert f_{\varphi(k)} \rvert \le \lvert f_0 \rvert + \lvert G \rvert \in L^p(\mu)$ almost everywhere.

## Fidelity

This is Brezis (2011), Chapter 4, Section 4.2, Theorem 4.9, printed p. 94, stated on an arbitrary measure space $(\alpha, \mu)$ for all $1 \le p \le \infty$ (without Brezis's standing $\sigma$-finiteness assumption). It matches the statement in `[[Dominated-Subsequence]]` (`AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated`), proved here directly in `AnalysisBase.Lp.ConvergenceTheorems`.

Vacuity check: `hp : 1 ≤ p` allows all $1 \le p \le \infty$, `hf` and `hf₀` enforce `MemLp`, and `eLpNorm` is the genuine $L^p$ seminorm (and $L^\infty$ essential supremum when $p = \infty$); any constant sequence in $L^p$ satisfies all hypotheses.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.9, p. 94] generalized: ours is on an arbitrary measure space, while Brezis assumes σ-finiteness throughout Chapter 4; all 1 ≤ p ≤ ∞ as printed, with the subsequence given by a strictly increasing map. Anchor: "there exist a subsequence".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ConvergenceTheorems`

**Lean:** `AnalysisBase.Lp.lp_limit_dominated_ae_subsequence`, in `AnalysisBase.Lp.ConvergenceTheorems`

```lean
AnalysisBase.Lp.lp_limit_dominated_ae_subsequence.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p : ENNReal} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) p μ) (hf₀ : MeasureTheory.MemLp f₀ p μ)
  (hlim : Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - f₀) p μ) Filter.atTop (nhds 0)) :
  ∃ φ h,
    StrictMono φ ∧
      MeasureTheory.MemLp h p μ ∧
        (∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun k => f (φ k) x) Filter.atTop (nhds (f₀ x))) ∧
          ∀ (k : ℕ), ∀ᵐ (x : α) ∂μ, |f (φ k) x| ≤ h x
```

**Proof record:** [[Lp-Limit-Dominated-AE-Subsequence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
