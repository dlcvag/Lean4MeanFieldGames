---
type: "theorem"
title: "Quasi-Fejer lemma with liminf conclusion"
summary: "Under the quasi-Fejer inequality with divergent weights the liminf of b_n is zero."
tags: ["analysis", "sequences", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.quasi_fejer"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.QuasiFejer"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Under the hypotheses of [[Quasi-Fejer-Summability]] ($E_n,a_n,b_n\ge0$, $\lambda_n>0$, real errors $e_n$ with $\sum_n|e_n|<\infty$), with $\sum\lambda_n=\infty$ one has $\liminf_n b_n=0$.

## Why it matters

The liminf form is the one used when the conclusion is fed into a subsequence argument or a lower semicontinuity step.

## Proof idea

Since $b_n\ge0$, the liminf is nonnegative. By [[Quasi-Fejer-Summability]], $b_n<\delta$ infinitely often for each $\delta>0$, so the liminf is at most $\delta$.

## Fidelity

No new hypothesis: $b_n\ge0$ makes the liminf well behaved in $\mathbb R$. As in [[Quasi-Fejer-Summability]], the errors $e_n$ may have either sign, with $\sum_n|e_n|<\infty$ (Lean's `Summable e`), which contains the classical case $e_n\ge0$. A project lemma; the Lean proof was adapted from a private formalization.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.QuasiFejer`

**Lean:** `AnalysisBase.FunctionalAnalysis.quasi_fejer`, in `AnalysisBase.FunctionalAnalysis.QuasiFejer`

```lean
AnalysisBase.FunctionalAnalysis.quasi_fejer {E a b e lam : ℕ → ℝ} (hE : ∀ (n : ℕ), 0 ≤ E n)
  (ha : ∀ (n : ℕ), 0 ≤ a n) (hb : ∀ (n : ℕ), 0 ≤ b n) (hlam : ∀ (n : ℕ), 0 < lam n)
  (h : ∀ (n : ℕ), E (n + 1) + a n + lam n * b n ≤ E n + e n) (hsum : Summable e) :
  (∃ L, Filter.Tendsto E Filter.atTop (nhds L)) ∧
    Summable a ∧
      (Summable fun n => lam n * b n) ∧ (¬Summable lam → Filter.liminf b Filter.atTop = 0)
```

**Proof record:** [[Quasi-Fejer-Liminf.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
