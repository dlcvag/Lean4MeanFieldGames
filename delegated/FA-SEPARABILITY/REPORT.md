# Task `FA-SEPARABILITY` Report

## Summary of Work

Implemented `lean/AnalysisBase/FunctionalAnalysis/Separability.lean` (namespace
`AnalysisBase.FunctionalAnalysis`) and wrote the signature proposal in
`docs/proposals/FA-SEPARABILITY.md`, formalizing Section 3.6 (pp. 73–76) and Exercise 3.24 (p. 85)
of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(`brezisFunctionalAnalysisSobolev2010`):

1. **`separableSpace_of_strongDual_separableSpace` (Theorem 3.26, p. 73, note `Separable-Dual-Implies-Separable`)**:
   If a real normed space `E` has a separable strong dual `StrongDual ℝ E`, then `E` is separable.
2. **`reflexive_and_separableSpace_iff_strongDual` (Corollary 3.27, p. 73, note `Reflexive-Separable-Iff-Dual-Separable`)**:
   A real Banach space `E` is reflexive and separable if and only if its strong dual
   `StrongDual ℝ E` is reflexive and separable. Also proved the companion theorems
   `separableSpace_iff_separableSpace_strongDual_of_reflexive` (for any reflexive real normed space,
   `SeparableSpace E ↔ SeparableSpace (StrongDual ℝ E)`) and `reflexive_iff_strongDual_reflexive`
   (Brezis, Corollary 3.21).
3. **`metrizableSpace_weakDual_closedBall_iff_separableSpace` (Theorem 3.28, p. 74, note `WeakStar-Ball-Metrizable-Iff-Separable`)**:
   The closed unit ball `WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1` in
   `WeakDual ℝ E` is metrizable if and only if `E` is separable. The reverse direction uses
   `WeakDual.metrizable_of_isCompact` and `WeakDual.isCompact_closedBall`; the forward direction
   extracts a sequence of finite sets `s n : Finset E` from `WeakDual.withSeminorms ℝ E` and metric
   balls of radius `1 / (n + 1)` around `0`, and proves that `⋃ n, s n` spans a dense subspace of
   `E` via geometric Hahn–Banach.
4. **`metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual` (Theorem 3.29, p. 74, and Exercise 3.24, p. 85, note `Weak-Ball-Metrizable-Iff-Dual-Separable`)**:
   The closed unit ball `(toWeakSpace ℝ E).symm ⁻¹' Metric.closedBall (0 : E) 1` in `WeakSpace ℝ E`
   is metrizable if and only if `StrongDual ℝ E` is separable. The reverse direction embeds the
   weak closed unit ball into the weak-\* closed unit ball of the bidual via
   `NormedSpace.isEmbedding_inclusionInDoubleDualWeak`; the forward direction combines countable
   weak neighborhood extraction at `0` with finite-set Goldstine (`finset_goldstine_unitBall`) and
   geometric Hahn–Banach in `StrongDual ℝ E`.

## Verification

- `LEAN_NUM_THREADS=4 lake build AnalysisBase.FunctionalAnalysis.Separability` — passed with 0 errors and 0 warnings.
- `LEAN_NUM_THREADS=4 lake exe check_axioms AnalysisBase.FunctionalAnalysis.Separability` — `check_axioms: OK (34 declarations)`.
- `LEAN_NUM_THREADS=4 python3 tools/mfg.py check` — `check_replay: OK (1322 declarations in 56 modules)`, `check_axioms: OK (1322 declarations)`, `coherence: 173 notes, 0 problems`.
