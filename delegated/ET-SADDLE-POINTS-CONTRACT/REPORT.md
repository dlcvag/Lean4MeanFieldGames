# Report: ET-SADDLE-POINTS-CONTRACT

## Summary

Added the 6 vault notes and the standalone challenge contract for `AnalysisBase.Convex.SaddlePoints` (Ekeland–Témam, Chapter VI, Section 1, Propositions VI.1.4–VI.1.7, pp. 168–171).

## Files Created

- `vault/AnalysisBase/Convex/Saddle-Point-Set-Eq-Prod.md` — `AnalysisBase.Convex.saddlePointSet_eq_prod`
- `vault/AnalysisBase/Convex/Saddle-Point-Components-Convex.md` — `AnalysisBase.Convex.convex_saddlePointComponents`
- `vault/AnalysisBase/Convex/Saddle-Point-First-Unique-Of-Strict-Convex.md` — `AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn`
- `vault/AnalysisBase/Convex/Saddle-Point-Second-Unique-Of-Strict-Concave.md` — `AnalysisBase.Convex.subsingleton_saddlePointSnd_of_strictConcaveOn`
- `vault/AnalysisBase/Convex/Saddle-Point-Iff-Variational-Inequalities.md` — `AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities`
- `vault/AnalysisBase/Convex/Saddle-Point-Add-Iff-Mixed-Variational-Inequalities.md` — `AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities`
- `Challenges/AnalysisBase/Convex/SaddlePoints.lean` — standalone Mathlib challenge with all 6 theorem signatures
- `Challenges/AnalysisBase/Convex/SaddlePoints.json` — challenge configuration targeting `AnalysisBase.Convex.SaddlePoints`

## Omissions, Unallocated Results, and Blocked Definitions

- None omitted: all 6 note names from the proposal correspond 1-to-1 to the 6 public theorems in `lean/AnalysisBase/Convex/SaddlePoints.lean`.
- No unallocated headline results and no new definitions.
- No blocked definitions: all 6 signatures use only Mathlib definitions (`IsSaddlePointOn`, `Convex`, `ConvexOn`, `ConcaveOn`, `StrictConvexOn`, `StrictConcaveOn`, `Set.Subsingleton`, `StrongDual`, `HasDerivAt`).

## Checks

- `lake build Challenges.AnalysisBase.Convex.SaddlePoints` succeeded cleanly (only expected `sorry` and `Mathlib` module-system warnings).

## Fidelity and Vacuity Notes

- No statements are vacuous or weaker than advertised.
- Fidelity notes document the corrections to four misprints in Ekeland–Témam (pp. 169–170): `𝒜` for `𝒜₀` in Proposition VI.1.5, `∂L/∂v` for `∂L/∂p` in eq. (1.20) of Proposition VI.1.6, and the duplicated `m(u, p̄)` and sign/variable error in eqs. (1.23)–(1.24) of Proposition VI.1.7.
