# Report: ABGU-APPROXIMATE-EXISTENCE

Proved `exists_regOperator_vi` (Corollary 3.17) in `Existence/Approximate.lean`, as in the
paper: `AnalysisBase.Monotone.exists_strong_vi` with `RectW1p0.reflexive`, `convex_admissibleSet`,
`isClosed_admissibleSet`, `regOperator_isMonotone`, `regOperator_isCoercive` and
`isHemicontinuousOperator_regOperator_admissibleSet`. Nonemptiness is not needed.
Only `0 < ε` is assumed (no `ε < 1`). No new definitions. Deviations from the paper: none.
