---
type: "theorem"
title: "Monotone sequences bounded above by an integrable function converge in $L^1$"
summary: "An a.e. monotone sequence of integrable functions bounded above by an integrable B has an a.e. limit F, and F is integrable with convergence in L1."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.integrable_and_tendsto_L1_of_monotone", "AnalysisBase.Lp.exists_ae_tendsto_of_monotone_bddAbove"]
challenge: "Challenges.AnalysisBase.Lp.MonotoneBoundedLimit"
task: "LP-MONOTONE-BOUNDED-L1-LIMIT"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(X,\mu)$ be a measure space, $f_n : X \to \mathbb{R}$ integrable, and $B$ integrable.

1. If $n \mapsto f_n(x)$ is nondecreasing for a.e. $x$ and $f_n \le B$ a.e. for every $n$, then there is $F : X \to \mathbb{R}$ with $f_n(x) \to F(x)$ for a.e. $x$.
2. If in addition $f_n(x) \to F(x)$ for a.e. $x$, then $F$ is integrable and $\int |f_n - F|\,d\mu \to 0$.

## Why it matters

Monotone sequences of subsolutions, truncations or value functions are routinely controlled from above by an integrable function. This is the form of monotone convergence needed to pass to the limit in $L^1$ without assuming a lower bound beyond $f_0$.

## Proof idea

For 1, take $F = \sup_n f_n$, which exists a.e. because a bounded monotone real sequence converges to its supremum (`tendsto_atTop_ciSup`). For 2, $f_0 \le F \le B$ a.e., so $f_0 \le f_n \le F \le B$ gives $|f_n - F| \le |f_0| + |B|$; dominated convergence (`tendsto_integral_of_dominated_convergence`) applied to $|f_n - F|$ with dominating function $|f_0| + |B|$ gives the limit $0$. Measurability of $F$ comes from `aestronglyMeasurable_of_tendsto_ae`.

## Fidelity

Hypotheses are a.e., matching the conclusion, and nothing is vacuous: the integrals are of integrable functions. The statement does not need an upper bound on $\int f_n$, since the bound by $B$ and the monotonicity from $f_0$ give domination. Mathlib has the monotone convergence theorem for nonnegative extended-real functions (`lintegral_tendsto_of_tendsto_of_monotone`) and the dominated convergence theorem, but no packaged statement of this form; these two lemmas wrap dominated convergence. The Lean proofs were adapted from one of the project's paper packages (`GomesUcer2026`), where they were used for monotone sequences of value functions. No printed source states them in this form: they are standard facts of integration theory.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MonotoneBoundedLimit`

**Lean:** `AnalysisBase.Lp.integrable_and_tendsto_L1_of_monotone`, in `AnalysisBase.Lp.MonotoneBoundedLimit`

```lean
AnalysisBase.Lp.integrable_and_tendsto_L1_of_monotone.{u_1} {X : Type u_1} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {f : ℕ → X → ℝ} {F B : X → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.Integrable (f n) μ) (hB : MeasureTheory.Integrable B μ)
  (hmono : ∀ᵐ (x : X) ∂μ, Monotone fun n => f n x) (hbd : ∀ (n : ℕ), ∀ᵐ (x : X) ∂μ, f n x ≤ B x)
  (hlim : ∀ᵐ (x : X) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (F x))) :
  MeasureTheory.Integrable F μ ∧
    Filter.Tendsto (fun n => ∫ (x : X), |f n x - F x| ∂μ) Filter.atTop (nhds 0)
```

**Proof record:** [[Monotone-Bounded-L1-Limit.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
