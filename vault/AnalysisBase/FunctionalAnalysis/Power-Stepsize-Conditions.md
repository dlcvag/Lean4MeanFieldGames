---
type: "theorem"
title: "Power step sizes satisfy the divergence and summability conditions"
summary: "The sequence (n+1)^(-q) is not summable, while its power kappa/(kappa-1) is, when 1 - 1/kappa < q <= 1."
tags: ["analysis", "sequences", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.stepsize_example"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.QuasiFejer"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $\kappa>1$ and $1-1/\kappa \lt q\le1$. Then $\sum_n(n+1)^{-q}=\infty$, while $\sum_n\big((n+1)^{-q}\big)^{\kappa/(\kappa-1)} \lt \infty$.

## Why it matters

These are the two step-size conditions that go with [[Quasi-Fejer-Summability]]: divergent weights and summable errors of order $\lambda_n^{\kappa'}$, $\kappa'=\kappa/(\kappa-1)$.

## Proof idea

Both sums are $p$-series: the first has exponent $-q\ge-1$, the second $-q\kappa/(\kappa-1) \lt -1$ because $q>(\kappa-1)/\kappa$.

## Fidelity

The index is shifted by one so that $\lambda_0=1$. A project lemma; the Lean proof was adapted from a private formalization.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.QuasiFejer`

**Lean:** `AnalysisBase.FunctionalAnalysis.stepsize_example`, in `AnalysisBase.FunctionalAnalysis.QuasiFejer`

```lean
AnalysisBase.FunctionalAnalysis.stepsize_example {κ q : ℝ} (hκ : 1 < κ) (hq : 1 - 1 / κ < q)
  (hq1 : q ≤ 1) :
  (¬Summable fun n => (↑n + 1) ^ (-q)) ∧ Summable fun n => ((↑n + 1) ^ (-q)) ^ (κ / (κ - 1))
```

**Proof record:** [[Power-Stepsize-Conditions.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
