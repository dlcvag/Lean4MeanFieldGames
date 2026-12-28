---
type: "theorem"
title: "Integral of a nonnegative periodic function over a long interval"
summary: "For f continuous, nonnegative and T-periodic on the real line and L > 0, the integral of f over [0, L] differs from L/T times the integral over one period by at most the integral over one period."
tags: ["analysis", "ergodic-theory"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le", "AnalysisBase.FunctionalAnalysis.periodic_intervalIntegral_sub_mean_abs_le"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

1. (Period $1$.) Let $f : \mathbb{R} \to \mathbb{R}$ be continuous, nonnegative and $1$-periodic, and let $L > 0$. Then
$$
\Bigl\lvert \int_0^L f(y) \, dy - L \int_0^1 f(y) \, dy \Bigr\rvert \le \int_0^1 f(y) \, dy .
$$
2. (Period $T$.) Let $T > 0$ and let $f : \mathbb{R} \to \mathbb{R}$ be continuous, nonnegative and $T$-periodic, and let $L > 0$. Then
$$
\Bigl\lvert \int_0^L f(y) \, dy - \frac{L}{T} \int_0^T f(y) \, dy \Bigr\rvert \le \int_0^T f(y) \, dy .
$$

## Why it matters

It is a quantitative ergodic theorem in one dimension: the average of a periodic function over $[0, L]$ is its mean up to an error of order $1/L$. Tran uses it in Section 6.4, on the optimal rate of convergence in periodic homogenization, to bound an error term in the one-dimensional setting (proof of Lemma 6.23, `lem: optimal upper bound 1d`), and notes that the bound is sharp.

## Proof idea

As in the book. Write $L = N + s$ with $N = \lfloor L/T \rfloor$ periods and a remainder $s \in [0, T)$. By periodicity $\int_0^{NT} f = N \int_0^T f$, so the difference is $\int_{NT}^{L} f - \tfrac{s}{T} \int_0^T f$, a difference of two numbers that both lie in $[0, \int_0^T f]$, because $f \ge 0$ and $s < T$. Its absolute value is at most $\int_0^T f$. Part 1 is part 2 with $T = 1$.

## Fidelity

Tran (2021), Lemma 6.24 (`lem:class-ineq`), `chapter-convextorus.tex`, lines 1308–1313, proof lines 1320–1328. Differences:

- The book takes $f \in C(\mathbb{T}, [0, \infty))$; the Lean represents it as a continuous, nonnegative, $1$-periodic function on $\mathbb{R}$ (Mathlib's `Function.Periodic f 1`), which is the same thing. Part 1 is the book's statement. Part 2, for any period $T > 0$, is an extension, from which part 1 follows.
- The integrals are Mathlib's interval integrals `∫ y in 0..L, f y`, which for $L > 0$ and continuous $f$ are the Riemann integrals of the book.

Vacuity check: the hypotheses are satisfiable (for instance $f = 1$, or $f(y) = 1 + \cos(2\pi y)$) and the conclusion is not trivial: for $f(y) = 1 + \cos(2\pi y)$ and $L = \tfrac14$ the left side of part 1 is $\tfrac{1}{2\pi}$ and the right side $1$, and the inequality fails without nonnegativity (for $f(y) = \cos(2\pi y)$, $L = \tfrac14$, the left side is $\tfrac{1}{2\pi} > 0$ and the right side $0$). Continuity makes every integral a true integral, so the junk value $0$ of non-integrable functions does not arise.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound`

**Lean:** `AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le`, in `AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound`

```lean
AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le {f : ℝ → ℝ}
  (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) (hf_nonneg : ∀ (x : ℝ), 0 ≤ f x) {L : ℝ}
  (hL : 0 < L) : |(∫ (y : ℝ) in 0..L, f y) - L * ∫ (y : ℝ) in 0..1, f y| ≤ ∫ (y : ℝ) in 0..1, f y
```

**Proof record:** [[Periodic-Integral-Mean-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
