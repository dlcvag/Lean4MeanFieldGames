---
type: "theorem"
title: "Reflexive spaces are weakly sequentially complete"
summary: "In a reflexive real normed space every weak Cauchy sequence converges weakly."
tags: ["analysis", "functional-analysis", "reflexivity", "weak-convergence"]
aliases: ["Friedman Theorem 4.10.9"]
lean: ["AnalysisBase.FunctionalAnalysis.exists_weakly_tendsto_of_weakly_cauchy_of_reflexive"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakSequentialCompleteness"
task: "FRIEDMAN-WEAK-SEQUENTIAL-COMPLETENESS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a real normed space that is reflexive: the canonical map from $E$ into its bidual $E^{**}$ is surjective. Let $(x_n)$ be a weak Cauchy sequence in $E$, that is, $(f(x_n))$ is a Cauchy sequence of real numbers for every $f \in E^*$. Then there is $y \in E$ such that $f(x_n) \to f(y)$ for every $f \in E^*$, so $(x_n)$ converges weakly to $y$.

## Why it matters

It lets a weak limit be produced from the convergence of each $f(x_n)$ alone, without first extracting a subsequence, and it complements [[Eberlein-Smulian-Sequential]].

## Proof idea

By the Banach–Steinhaus theorem applied to the images of $x_n$ in $E^{**}$, a weak Cauchy sequence is bounded in norm. By [[Eberlein-Smulian-Sequential]], a subsequence converges weakly to some $y$. For each $f \in E^*$ the whole sequence $f(x_n)$ converges, and its subsequence converges to $f(y)$, so $f(x_n) \to f(y)$.

## Fidelity

- **Source:** Friedman (1982), *Foundations of Modern Analysis*, Theorem 4.10.9, printed p. 163 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`), read from the scan. The proof follows the book's, which uses Theorem 4.10.7 for boundedness and the proof of Theorem 4.10.8 for the subsequence.
- **Scalars:** Friedman's normed linear spaces are real or complex. The statement fixes real scalars, as the library's other results on reflexivity do, so the complex case isn't covered.
- **Reflexivity and weak convergence:** Reflexivity is surjectivity of `NormedSpace.inclusionInDoubleDual ℝ E`, as in the book, where $E$ is reflexive when its natural embedding is onto $E^{**}$. Completeness isn't assumed, since a reflexive space is complete. A weak Cauchy sequence is one for which $\lim_n f(x_n)$ exists for every $f \in E^*$, which in $\mathbb{R}$ is the same as $(f(x_n))$ being Cauchy. Weak convergence is written out against every functional, so no weak topology appears in the statement.
- **Vacuity check:** The hypotheses hold, for example, for any convergent sequence in a Hilbert space. The conclusion has no partial operation in it.
- **Origin:** Salvaged on 3 December 2026 from the archived branch `archive/feat/friedman-a` (file `lean/AnalysisBase/FunctionalAnalysis/WeakSequentialCompleteness.lean`), where it was written by Claude. The library already had the Hilbert case as a private lemma of `AnalysisBase.FunctionalAnalysis.SeparableHilbert`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakSequentialCompleteness`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_weakly_tendsto_of_weakly_cauchy_of_reflexive`, in `AnalysisBase.FunctionalAnalysis.WeakSequentialCompleteness`

```lean
AnalysisBase.FunctionalAnalysis.exists_weakly_tendsto_of_weakly_cauchy_of_reflexive.{u_1}
  {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hE : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E)) {x : ℕ → E}
  (hx : ∀ (f : StrongDual ℝ E), CauchySeq fun n => f (x n)) :
  ∃ y, ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f y))
```

**Proof record:** [[Reflexive-Weakly-Sequentially-Complete.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
