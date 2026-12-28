---
type: "theorem"
title: "Lebesgue dominated convergence theorem in $L^1$"
summary: "An almost-everywhere convergent sequence in $L^1(\\mu)$ dominated in absolute value by an integrable function has an integrable limit and converges to it in $L^1(\\mu)$."
tags: ["analysis", "lp-spaces", "measure-theory", "convergence"]
aliases: []
lean: ["AnalysisBase.Lp.lebesgue_dominated_convergence"]
challenge: "Challenges.AnalysisBase.Lp.ConvergenceTheorems"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $(f_n)_{n \in \mathbb{N}}$ be a sequence of functions in $L^1(\alpha, \mu)$, and let $f_0, g : \alpha \to \mathbb{R}$ with $g \in L^1(\alpha, \mu)$. Suppose that:

1. $f_n(x) \to f_0(x)$ as $n \to \infty$ for $\mu$-almost every $x \in \alpha$;
2. for every $n \in \mathbb{N}$, $\lvert f_n(x) \rvert \le g(x)$ for $\mu$-almost every $x \in \alpha$.

Then $f_0 \in L^1(\alpha, \mu)$ and
$$
\Vert f_n - f_0 \Vert_{L^1(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$

## Why it matters

Dominated convergence in $L^1$ is the primary workhorse for passing to the limit in integrals and weak formulations of PDEs.

## Proof idea

Almost-everywhere strong measurability of $f_0$ follows from `aestronglyMeasurable_of_tendsto_ae`, and finiteness of $\int \lvert f_0 \rvert \, d\mu$ follows from `hasFiniteIntegral_of_dominated_convergence`. Finally, `tendsto_lintegral_norm_of_dominated_convergence` gives convergence of `eLpNorm (f n - f₀) 1 μ` to $0$.

## Fidelity

This is Brezis (2011), Chapter 4, Section 4.1, Theorem 4.2, printed p. 90, stated on an arbitrary measure space $(\alpha, \mu)$ without Brezis's standing $\sigma$-finiteness assumption. $L^1$ convergence is formulated via `Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0)`.

Vacuity check: all $f_n$ and $g$ are `Integrable` with respect to $\mu$, so `eLpNorm (f n - f₀) 1 μ` is the genuine $L^1$ seminorm and no degenerate defaults are invoked; any constant sequence of an integrable function satisfies all hypotheses.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.2, p. 90] generalized: ours holds on an arbitrary measure space, while Brezis assumes σ-finiteness throughout Chapter 4; the limit f_0 is an arbitrary function whose membership in L^1 is part of the conclusion, as in the book. Anchor: "dominated convergence theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ConvergenceTheorems`

**Lean:** `AnalysisBase.Lp.lebesgue_dominated_convergence`, in `AnalysisBase.Lp.ConvergenceTheorems`

```lean
AnalysisBase.Lp.lebesgue_dominated_convergence.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {f : ℕ → α → ℝ} {f₀ g : α → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.Integrable (f n) μ) (hg : MeasureTheory.Integrable g μ)
  (hae : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (f₀ x)))
  (hdom : ∀ (n : ℕ), ∀ᵐ (x : α) ∂μ, |f n x| ≤ g x) :
  MeasureTheory.Integrable f₀ μ ∧
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - f₀) 1 μ) Filter.atTop (nhds 0)
```

**Proof record:** [[Lebesgue-Dominated-Convergence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
