---
type: "theorem"
title: "Intermediate $L^q$ convergence from $L^p$ convergence and uniform $L^r$ bounds"
summary: "If $f_n \\to g$ in $L^p(\\mu)$ and both $f_n$ and $g$ are bounded by $C < \\infty$ in $L^r(\\mu)$, then $f_n \\to g$ in $L^q(\\mu)$ for every $1 \\le p \\le q < r \\le \\infty$."
tags: ["analysis", "lp-spaces", "interpolation", "convergence", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le"]
challenge: "Challenges.AnalysisBase.Lp.IntermediateConvergence"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $E$ be a normed abelian group, let $1 \le p \le q < r \le \infty$, and let $C \in [0, \infty)$. Suppose $f_n, g : \alpha \to E$ satisfy $\Vert f_n - g \Vert_{L^p(\mu)} \to 0$ as $n \to \infty$, $\Vert f_n \Vert_{L^r(\mu)} \le C$ for all $n \in \mathbb{N}$, and $\Vert g \Vert_{L^r(\mu)} \le C$. Then
$$
\Vert f_n - g \Vert_{L^q(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$

## Why it matters

This is the directly usable application form of $L^p$ interpolation convergence when a priori bounds are known separately for $f_n$ and $g$ in $L^r(\mu)$.

## Proof idea

By the triangle inequality in $L^r(\mu)$ (`eLpNorm_sub_le`), $\Vert f_n - g \Vert_{L^r(\mu)} \le 2 C < \infty$, and `tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le` gives the conclusion.

## Fidelity

No source prints this statement; it is a project lemma. The nearest printed result is Brezis (2011), Chapter 4, Exercise 4.5, part 3, printed p. 119 (not Exercise 4.16, which is about weak convergence). With Brezis's letters it reads: for $1 \le p < \infty$ and $1 \le q \le \infty$, if $f_n \in L^p \cap L^q$, $f \in L^p$, $f_n \to f$ in $L^p$ and $\Vert f_n \Vert_{L^q} \le C$, then $f \in L^r$ and $f_n \to f$ in $L^r$ for every $r$ between $p$ and $q$ with $r \ne q$. His $q$ may lie on either side of $p$, and his $q$ is this note's $r$ and his $r$ is this note's $q$. This note proves less than the exercise in two ways: it covers only the ordering $p \le q < r$ (Brezis's $p \le r < q$), not the ordering in which his $q$ is below $p$, for example $p=2$ with the bound in $L^1$; and it assumes the bound $\Vert g \Vert_{L^r} \le C$ for the limit, which the exercise derives instead of assuming. The statement follows from [[Lp-Intermediate-Convergence-Sub]] and the triangle inequality, applied to $f_n - g$, whose $L^r$ norm is at most $2C$. The exponents satisfy $1 \le p \le q < r \le \infty$, which includes the trivial case $q = p$, and the target is a normed abelian group $E$ rather than the real line, with no $\sigma$-finiteness.

Vacuity check: finite `eLpNorm` bounds on $f_n$ and $g$ in $L^r(\mu)$ with $r \ge 1$ automatically guarantee almost-everywhere strong measurability of $f_n$, $g$, and $f_n - g$, and all `eLpNorm` terms are genuine seminorms.

## References

- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.5, part 3, p. 119] variant: the exercise has f_n in L^p ∩ L^q, f in L^p, ‖f_n‖_q ≤ C and concludes f ∈ L^r and f_n → f in L^r for r between p and q, r ≠ q, with q on either side of p; ours (letters exchanged) covers only p ≤ q < r ≤ ∞, assumes the bound ‖g‖_r ≤ C for the limit rather than deducing it, and takes values in a normed abelian group with no σ-finiteness. Anchor: "Let 1 ≤ p < ∞ and 1 ≤ q ≤ ∞".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.IntermediateConvergence`

**Lean:** `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le`, in `AnalysisBase.Lp.IntermediateConvergence`

```lean
AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le.{u_1, u_2} {α : Type u_1}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} {E : Type u_2} [NormedAddCommGroup E]
  {p q r C : ENNReal} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q < r) (hC : C ≠ ⊤) {f : ℕ → α → E}
  {g : α → E}
  (hconv : Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - g) p μ) Filter.atTop (nhds 0))
  (hf : ∀ (n : ℕ), MeasureTheory.eLpNorm (f n) r μ ≤ C) (hg : MeasureTheory.eLpNorm g r μ ≤ C) :
  Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - g) q μ) Filter.atTop (nhds 0)
```

**Proof record:** [[Lp-Intermediate-Convergence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
