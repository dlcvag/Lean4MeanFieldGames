# Report: `TRAN-ALMOST-PERIODIC`

## Summary

Formalized Definition 5.1 (`chapter-almostperiodic.tex`, lines 58–65) and Example 5.2
(`chapter-almostperiodic.tex`, lines 69–91) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* in
`lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean`, together with its proposal in
`docs/proposals/TRAN-ALMOST-PERIODIC.md`.

## Files Created

- `docs/proposals/TRAN-ALMOST-PERIODIC.md`: proposed note names, readable statements, and exact
  Lean signatures.
- `lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean` (namespace
  `AnalysisBase.FunctionalAnalysis`):
  - `translate`, `IsAlmostPeriodic` (Definition 5.1)
  - `isAlmostPeriodic_iff_totallyBounded`, `isAlmostPeriodic_iff_seq` (totally bounded and Bochner
    sequential equivalences)
  - `isAlmostPeriodic_zero`, `IsAlmostPeriodic.add`, `isAlmostPeriodic_sum` (closure under zero,
    binary sum, and finite sums)
  - `isAlmostPeriodic_of_periodic_scale`, `isAlmostPeriodic_of_isPeriodic` (Example 5.2(1) for
    `(sℤ)ⁿ`-periodic functions with `s > 0`, and `ℤⁿ`-periodic via `AnalysisBase.Domains.IsPeriodic`)
  - `isAlmostPeriodic_sum_of_periodic_scale` (Example 5.2(2) for finite sums of `(sᵢℤ)ⁿ`-periodic
    functions)

## Existing Library / Mathlib Reuse

- Searched Mathlib and `lean/` for almost periodic functions; none existed.
- Reused `BoundedContinuousFunction` (uniform norm), `AnalysisBase.Domains.IsPeriodic`
  (`lean/AnalysisBase/Spec/Domains/Torus.lean`, line 27), `isCompact_iff_totallyBounded_isComplete`,
  `isCompact_iff_isSeqCompact`, and `isCompact_univ_pi`.

## New Definitions (Requiring Owner Approval)

1. `AnalysisBase.FunctionalAnalysis.translate` (`lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean`)
2. `AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic` (`lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean`)

## Proof Fidelity Notes

- Example 5.2(1) follows Tran's proof verbatim (`chapter-almostperiodic.tex`, lines 72–82):
  decompose `z k = r k + t k` with `r k ∈ (sℤ)ⁿ` and `t k ∈ [0, s]ⁿ`, extract a convergent
  subsequence `t (φ j) → t₀` by compactness of `[0, s]ⁿ`, and use uniform continuity of `V` to
  conclude uniform convergence `translate V (z (φ j)) = translate V (t (φ j)) → translate V t₀`.
- Example 5.2(2) follows Tran's "similar argument" by proving `IsAlmostPeriodic.add` via iterated
  subsequence extraction and inducing over finite sums (`isAlmostPeriodic_sum`).

## Misprints and Remaining Items

- No misprints were found in Definition 5.1 or Example 5.2 (`chapter-almostperiodic.tex`,
  lines 58–91).
- Nothing is left unproved.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.AlmostPeriodic check_axioms`: succeeded.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.AlmostPeriodic`:
  `check_axioms: OK (50 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
