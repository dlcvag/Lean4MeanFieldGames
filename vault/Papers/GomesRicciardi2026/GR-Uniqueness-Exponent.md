---
type: "definition"
title: "Growth exponents for uniqueness (Assumption hp4)"
summary: "r > N q / (N q + q - N)."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.HypothesisUniqueness"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

The exponents $q,r$ satisfy the **uniqueness condition** in dimension $N$ if
$$r>\frac{Nq}{Nq+q-N}.$$

## Why it matters

It is a hypothesis of both halves of the main theorem ([[GR-Theorem-Mainalt-Existence]], [[GR-Theorem-Mainalt-Uniqueness]]). The proof of uniqueness uses it in the localized energy identity (`lem81`); the proof of existence does not use it.

## Fidelity

This is Assumption `hp4`, item `item9` (`final_version.tex`, l. 757–762), word for word. For $q>1$ the denominator is $Nq+q-N=N(q-1)+q>0$, so there is no division by zero.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.HypothesisUniqueness`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.HypothesisUniqueness (N : ℕ) (q r : ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
