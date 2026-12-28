---
type: "theorem"
title: "Equivalence of Simple-Function Definitions of Integrability"
summary: "Bochner integrability of a real-valued function is equivalent to approximation by a mean-Cauchy sequence of integrable simple functions converging either almost everywhere or in measure."
tags: ["measure-theory", "integration", "simple-functions", "convergence-in-measure"]
aliases: ["Simple-Function-Integrability-Equivalence", "Friedman Theorem 2.6.1"]
lean: ["AnalysisBase.Lp.integrable_tfae", "AnalysisBase.Lp.exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure"]
challenge: "Challenges.AnalysisBase.Lp.MeasureComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $f : \alpha \to \mathbb{R}$. The following three conditions are equivalent:

1. $f$ is Bochner integrable with respect to $\mu$.
2. There exists a sequence $(s_n)_{n \in \mathbb{N}}$ of $\mu$-integrable simple functions $s_n : \alpha \to \mathbb{R}$ that is Cauchy in the mean, meaning $\int_\alpha \lvert s_n(x) - s_m(x) \rvert \, d\mu(x) \to 0$ as $(n, m) \to \infty$, and converges to $f(x)$ as $n \to \infty$ for $\mu$-almost every $x \in \alpha$.
3. There exists a sequence $(s_n)_{n \in \mathbb{N}}$ of $\mu$-integrable simple functions $s_n : \alpha \to \mathbb{R}$ that is Cauchy in the mean and converges to $f$ in measure with respect to $\mu$.

In particular, conditions (2) and (3) are equivalent to each other.

## Why it matters

This result bridges Mathlib's Bochner integrability with Friedman's constructive simple-function definition of the Lebesgue integral, confirming that almost everywhere convergence and convergence in measure yield the same class of integrable functions.

## Proof idea

From (1) to (2), replace $f$ by an a.e. equal measurable representative and use Mathlib's simple-function approximation `SimpleFunc.approxOn`, which converges pointwise and in $L^1$ (hence is mean-Cauchy). From (2) to (3), Chebyshev's inequality shows that a mean-Cauchy sequence is Cauchy in measure, so completeness of convergence in measure produces a limit in measure $g$; extracting an a.e. convergent subsequence identifies $g = f$ almost everywhere. From (3) to (1), the mean-Cauchy condition bounds the $L^1$-seminorms of $(s_n)$ eventually by a finite constant, and lower semicontinuity of the $L^1$-seminorm under convergence in measure gives integrability of $f$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 2, Section 2.6, Definition 2.6.1 and Theorem 2.6.1, printed p. 42.
- **Differences:** Friedman states Definition 2.6.1 and Theorem 2.6.1 for measurable extended real-valued functions (and then deduces a.e. finiteness on p. 43); Lean states the equivalence for `f : α → ℝ` without an explicit measurability hypothesis on `f`, since each of the three conditions automatically implies `AEStronglyMeasurable f μ`. In addition to the direct equivalence `exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure` (Theorem 2.6.1), `integrable_tfae` also establishes equivalence with Mathlib's `Integrable f μ`.
- **Vacuity check:** Because `∀ n, Integrable (s n) μ` is required inside each existential, every difference `|s p.1 - s p.2|` is genuinely Bochner integrable, so the mean-Cauchy integrals are never degenerate zeros of non-integrable functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MeasureComplements`

**Lean:** `AnalysisBase.Lp.integrable_tfae`, in `AnalysisBase.Lp.MeasureComplements`

```lean
AnalysisBase.Lp.integrable_tfae.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f : α → ℝ} :
  [MeasureTheory.Integrable f μ,
      ∃ s,
        (∀ (n : ℕ), MeasureTheory.Integrable (⇑(s n)) μ) ∧
          Filter.Tendsto (fun p => ∫ (x : α), |(s p.1) x - (s p.2) x| ∂μ) Filter.atTop (nhds 0) ∧
            ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => (s n) x) Filter.atTop (nhds (f x)),
      ∃ s,
        (∀ (n : ℕ), MeasureTheory.Integrable (⇑(s n)) μ) ∧
          Filter.Tendsto (fun p => ∫ (x : α), |(s p.1) x - (s p.2) x| ∂μ) Filter.atTop (nhds 0) ∧
            MeasureTheory.TendstoInMeasure μ (fun n x => (s n) x) Filter.atTop f].TFAE
```

**Proof record:** [[Simple-Function-Integrability-Equivalence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
