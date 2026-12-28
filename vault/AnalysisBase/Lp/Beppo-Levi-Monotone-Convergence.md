---
type: "theorem"
title: "Monotone convergence theorem (Beppo Levi) in $L^1$"
summary: "An almost-everywhere monotone increasing sequence in $L^1(\\mu)$ with uniformly bounded integrals converges almost everywhere and in $L^1(\\mu)$ to an integrable function."
tags: ["analysis", "lp-spaces", "measure-theory", "convergence"]
aliases: []
lean: ["AnalysisBase.Lp.beppo_levi_monotone_convergence"]
challenge: "Challenges.AnalysisBase.Lp.ConvergenceTheorems"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $(f_n)_{n \in \mathbb{N}}$ be a sequence of functions in $L^1(\alpha, \mu)$ such that:

1. for $\mu$-almost every $x \in \alpha$, the sequence $n \mapsto f_n(x)$ is monotone increasing;
2. there exists $C \in \mathbb{R}$ such that $\int_\alpha f_n \, d\mu \le C$ for all $n \in \mathbb{N}$.

Then there exists $f_0 \in L^1(\alpha, \mu)$ such that $f_n(x) \to f_0(x)$ as $n \to \infty$ for $\mu$-almost every $x \in \alpha$, and
$$
\Vert f_n - f_0 \Vert_{L^1(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$

## Why it matters

Beppo Levi's monotone convergence theorem in $L^1$ is a core tool for constructing limits of monotone sequences of integrable functions and passing to the limit under the integral sign in PDE and variational arguments.

## Proof idea

Shift by $f_0$ to obtain nonnegative monotone functions $g_n(x) = \mathrm{ofReal}(f_n(x) - f_0(x)) \in [0, \infty]$ with supremum $G(x) = \sup_n g_n(x)$. By the extended-nonnegative monotone convergence theorem (`lintegral_iSup'`), $\int G \, d\mu \le \mathrm{ofReal}(C - \int f_0 \, d\mu) < \infty$, so $G < \infty$ almost everywhere and $f_\infty = f_0 + G.\mathrm{toReal}$ is integrable. Then $f_n \to f_\infty$ almost everywhere with $\lvert f_n \rvert \le \lvert f_0 \rvert + \lvert f_\infty \rvert$, and dominated convergence yields $L^1$ convergence.

## Fidelity

This is Brezis (2011), Chapter 4, Section 4.1, Theorem 4.1, printed p. 90. Stated on an arbitrary measure space $(\alpha, \mu)$ without Brezis's standing $\sigma$-finiteness assumption. Pointwise almost-everywhere monotonicity is stated as `∀ᵐ x ∂μ, Monotone fun n => f n x`, and $L^1$ convergence via `eLpNorm (f n - f₀) 1 μ → 0`.

Vacuity check: each $f_n$ is `Integrable (f n) μ`, so $\int f_n \, d\mu$ is a genuine Bochner integral rather than the zero default; `eLpNorm (f n - f₀) 1 μ` is the genuine $L^1$ seminorm for integrable functions; any constant sequence of an integrable function satisfies all hypotheses.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.1, p. 90] generalized: Brezis assumes throughout Chapter 4 that the measure is $\sigma$-finite (p. 89), which this note doesn't. His hypothesis $\sup_n \int f_n < \infty$ is written here as a bound $\int f_n \le C$, and his limit $f$ as $f_0$. Anchor: "monotone convergence theorem, Beppo Levi".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ConvergenceTheorems`

**Lean:** `AnalysisBase.Lp.beppo_levi_monotone_convergence`, in `AnalysisBase.Lp.ConvergenceTheorems`

```lean
AnalysisBase.Lp.beppo_levi_monotone_convergence.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {f : ℕ → α → ℝ} (hf : ∀ (n : ℕ), MeasureTheory.Integrable (f n) μ)
  (hmono : ∀ᵐ (x : α) ∂μ, Monotone fun n => f n x)
  (hbdd : ∃ C, ∀ (n : ℕ), ∫ (x : α), f n x ∂μ ≤ C) :
  ∃ f₀,
    MeasureTheory.Integrable f₀ μ ∧
      (∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (f₀ x))) ∧
        Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - f₀) 1 μ) Filter.atTop (nhds 0)
```

**Written proof:** [[Beppo-Levi-Monotone-Convergence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
