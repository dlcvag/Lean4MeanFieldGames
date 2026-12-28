# MONOTONE-ROOT-C1: report

File: `lean/AnalysisBase/FunctionalAnalysis/MonotoneRootC1.lean` (about 270 lines). All three
results proved; no `sorry`; standard axioms only. Strategy: Mathlib's bivariate implicit function
theorem `implicitFunctionOfBivariate` at `(θ₀, R θ₀)`; the local implicit function agrees with `R`
on `[a, b]` near `θ₀` by uniqueness of the root in the open set `J` (continuity of `ψ` puts
`ψ θ` in `J`); this identifies the one-sided derivative of `R` without assuming continuity of `R`.
Adapted from an existing one-dimensional proof (existence, sign of the derivative).

## Statements and changes from TASK.md

* `hasDerivWithinAt_root`: as proposed, without the unused hypothesis `a ≤ b`.
* `contDiffOn_root`: keeps `a ≤ b` (the singleton case `a = b` is handled separately).
* `strictMonoOn_root`, plus `strictAntiOn_root` (`> 0`), `monotoneOn_root` (`≤ 0`),
  `antitoneOn_root` (`≥ 0`).
* `existsUnique_root` (part 3): for one parameter value, `g` continuous and strictly decreasing
  on an order-connected `J`, positive somewhere and negative somewhere on `J`; conclusion
  `∃! r, r ∈ J ∧ g r = 0`. Stated for a single `θ` (apply it for each `θ`).
* `∂ᵣG ≠ 0` at the root is a hypothesis (not derived), as the task requires.

## New definitions

None.

## Doubts

None known.
