---
type: "theorem"
title: "A set of reals that is not Lebesgue measurable"
summary: "There is a subset of the real line that is not Lebesgue measurable."
tags: ["measure-theory", "lebesgue-measure", "vitali-set"]
aliases: ["Vitali set", "Friedman Theorem 1.6.1"]
lean: ["AnalysisBase.Lp.exists_not_nullMeasurableSet_real"]
challenge: "Challenges.AnalysisBase.Lp.VitaliSet"
task: "FRIEDMAN-NON-MEASURABLE-SET"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

There exists a set $S \subseteq \mathbb{R}$ that is not Lebesgue measurable: $S$ is not measurable for the completion of Lebesgue measure on $\mathbb{R}$, that is, there is no Borel set $B$ such that the symmetric difference of $S$ and $B$ is contained in a Lebesgue null set.

## Why it matters

It shows that Lebesgue measure can't be extended to all subsets of $\mathbb{R}$ as a translation-invariant countably additive measure, which is why measurability hypotheses appear throughout the library.

## Proof idea

The proof is Friedman's. Choose, in each class of $\mathbb{R}$ modulo $\mathbb{Q}$, one representative in $[0, 1/2]$, and let $F$ be the set of these representatives. If $F$ were measurable, its translates $F + 1/(k+2)$, $k = 0, 1, 2, \dots$, would be pairwise disjoint subsets of $[0, 1]$, all of measure $\lvert F \rvert$, so $\lvert F \rvert = 0$. But the translates $F + q$, $q \in \mathbb{Q}$, cover $\mathbb{R}$, so $\mathbb{R}$ would be a countable union of null sets, which is impossible.

## Fidelity

- **Source:** Friedman (1982), *Foundations of Modern Analysis*, Theorem 1.6.1, printed p. 14 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`), read from the scan.
- **Measurability:** Friedman calls Lebesgue measurable the sets measurable for the Lebesgue outer measure in the sense of Carathéodory. These are exactly the sets measurable for the completion of Lebesgue measure, which Mathlib calls `NullMeasurableSet s volume`. The statement uses that predicate, which is weaker than Borel measurability, so the theorem is the stronger of the two readings.
- **Vacuity check:** The statement has no hypotheses, and the conclusion is an existence of a set with a property, with no partial operation in it.
- **Origin:** The Lean proof has been on `main` since 23 November 2026, in `AnalysisBase.Lp.VitaliSet`, without a note or challenge. This note and its challenge were added on 3 December 2026, when the owner chose to bring the result into `v0.1` from the archived branch `archive/feat/friedman-a`, whose copy of it duplicated the one on `main` and was dropped.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.VitaliSet`

**Lean:** `AnalysisBase.Lp.exists_not_nullMeasurableSet_real`, in `AnalysisBase.Lp.VitaliSet`

```lean
AnalysisBase.Lp.exists_not_nullMeasurableSet_real :
  ∃ s, ¬MeasureTheory.NullMeasurableSet s MeasureTheory.volume
```

**Proof record:** [[Non-Lebesgue-Measurable-Set.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
