---
type: "theorem"
title: "Quasi-Fejer sequences: convergence and summability"
summary: "A nonnegative sequence with a summable perturbation of Fejer decrease converges, and the dissipation terms are summable; with divergent weights b_n is small infinitely often."
tags: ["analysis", "sequences", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.quasi_fejer_frequently"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.QuasiFejer"
task: "SEQUENCES-QUASI-FEJER"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E_n,a_n,b_n\ge0$, $\lambda_n>0$ and $e_n\in\mathbb R$ with $E_{n+1}+a_n+\lambda_nb_n\le E_n+e_n$ for all $n$ and $\sum_n|e_n|<\infty$. Then $E_n$ converges, $\sum a_n<\infty$ and $\sum\lambda_nb_n<\infty$. If moreover $\sum\lambda_n=\infty$, then for every $\delta>0$ one has $b_n<\delta$ for infinitely many $n$.

## Why it matters

This is the standard tool for convergence of iterative schemes whose step sizes are not summable but whose errors are: the energy $E_n$ is controlled, the dissipation is summable, and a measure of non-optimality $b_n$ tends to zero along a subsequence.

## Proof idea

The modified energy $E_n-\sum_{i<n}e_i$ is nonincreasing and bounded below, which makes $E_n$ convergent and telescopes the partial sums of $a_n+\lambda_nb_n$. If $b_n\ge\delta$ eventually, then $\sum\lambda_n\delta\le\sum\lambda_nb_n<\infty$.

## Fidelity

The classical quasi-Fejér lemma assumes $e_n\ge0$ and $\sum e_n<\infty$. The statement here allows errors of either sign and asks for $\sum_n|e_n|<\infty$, which is what Lean's `Summable e` means for a real sequence; with $e_n\ge0$ it is the classical statement, so this is a generalization and drops no hypothesis. No printed source is cited, so this is a project lemma (section 7 of `plan.md`). The Lean proof was adapted from a private formalization.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.QuasiFejer`

**Lean:** `AnalysisBase.FunctionalAnalysis.quasi_fejer_frequently`, in `AnalysisBase.FunctionalAnalysis.QuasiFejer`

```lean
AnalysisBase.FunctionalAnalysis.quasi_fejer_frequently {E a b e lam : ℕ → ℝ}
  (hE : ∀ (n : ℕ), 0 ≤ E n) (ha : ∀ (n : ℕ), 0 ≤ a n) (hb : ∀ (n : ℕ), 0 ≤ b n)
  (hlam : ∀ (n : ℕ), 0 < lam n) (h : ∀ (n : ℕ), E (n + 1) + a n + lam n * b n ≤ E n + e n)
  (hsum : Summable e) :
  (∃ L, Filter.Tendsto E Filter.atTop (nhds L)) ∧
    Summable a ∧
      (Summable fun n => lam n * b n) ∧
        (¬Summable lam → ∀ δ > 0, ∃ᶠ (n : ℕ) in Filter.atTop, b n < δ)
```

**Proof record:** [[Quasi-Fejer-Summability.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
