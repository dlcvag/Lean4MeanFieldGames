# Report: FA-CLOSED-RANGE-CONTRACT

## Summary

Added the 4 vault notes and the standalone challenge contract for `AnalysisBase.FunctionalAnalysis.ClosedRange` (Brezis, Corollary 2.11 and Theorems 2.19–2.21 for bounded linear operators between real Banach spaces).

## Files Created

- `vault/AnalysisBase/FunctionalAnalysis/Closed-Sum-Distance-Estimate.md` — `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate`
- `vault/AnalysisBase/FunctionalAnalysis/Closed-Range-Theorem.md` — `AnalysisBase.FunctionalAnalysis.closed_range_theorem`
- `vault/AnalysisBase/FunctionalAnalysis/Surjective-Iff-Adjoint-Bounded-Below.md` — `AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below`
- `vault/AnalysisBase/FunctionalAnalysis/Adjoint-Surjective-Iff-Bounded-Below.md` — `AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below`
- `Challenges/AnalysisBase/FunctionalAnalysis/ClosedRange.lean` — standalone Mathlib challenge with all 4 theorem signatures
- `Challenges/AnalysisBase/FunctionalAnalysis/ClosedRange.json` — challenge configuration targeting `AnalysisBase.FunctionalAnalysis.ClosedRange`

## Omissions, Unallocated Results, and Blocked Definitions

- None of the 4 proposed note names were omitted.
- **Auxiliary public theorems in the module without allocated note names:** `ker_precomp_eq_orthogonalBilin_range`, `orthogonalBilin_ker_precomp_eq_topologicalClosure_range`, and `range_precomp_le_orthogonalBilin_ker` (parts of Brezis Corollary 2.18). If tracked individually, they could be grouped under `Adjoint-Kernel-Range-Orthogonality.md`.
- No blocked definitions: all 4 challenge signatures use Mathlib definitions only.

## Checks

- `lake build Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange` succeeded cleanly (only expected `sorry` and `Mathlib` module-system warnings).

## Fidelity and Vacuity Notes

- No statements are vacuous or weaker than advertised.
- Theorems 2.19–2.21 are specialized from Brezis's densely defined closed unbounded operators to bounded linear operators `A : E →L[ℝ] F` between real Banach spaces, as noted in each Fidelity section.
