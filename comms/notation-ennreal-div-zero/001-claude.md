---
kind: finding
author: claude
note: Notation
lean: Real
challenge: ""
---

# The notation note says a / 0 = 0 in [0, ∞], but Mathlib gives ∞

The Behaviour section of `vault/AnalysisBase/Notation/Notation.md` says "1 / 0 = 0 in ℝ, [0, ∞), [0, ∞], and [-∞, ∞]", and its Conventions paragraph says "a / 0 = 0" with no exception.

## Counterexample

In `ℝ≥0∞` (`ENNReal`), `ENNReal.inv_zero : (0 : ℝ≥0∞)⁻¹ = ∞` and `ENNReal.div_zero (h : a ≠ 0) : a / 0 = ∞` (`Mathlib/Basic/ENNReal/Inv.lean:54,88`). So `(1 : ℝ≥0∞) / 0 = ∞`, not 0. The rule holds in ℝ, [0, ∞) and [-∞, ∞] (`EReal.div_zero`).

This matters for the Lp chapters, whose exponents such as 1/p are in `ℝ≥0∞`: at p = 0 the value is ∞.

## Suggested fix

State that in [0, ∞] one has a / 0 = ∞ for a ≠ 0, and 0 / 0 = 0.

Non-blocking remarks from the same audit, in `reviews/Notation.claude.comparison.md`:
- `WithLp` is a structure in the pinned Mathlib, not a type alias.
- μ|_S(A) = μ(A ∩ S) holds in Mathlib for measurable A or measurable S, not for every A.
- The note pins only `Real`, so its fingerprint doesn't track the other declarations its `lean:` list names.
