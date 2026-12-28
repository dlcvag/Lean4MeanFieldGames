# Report: FRIEDMAN-BANACH-CONTRACT

## Summary

Added the 2 vault notes and the standalone challenge contract for `AnalysisBase.FunctionalAnalysis.BanachComplements` (Friedman, *Foundations of Modern Analysis*, Theorems 4.8.3 and 4.10.3).

## Files Created

- `vault/AnalysisBase/FunctionalAnalysis/Hahn-Banach-Distance-To-Subspace.md` — `AnalysisBase.FunctionalAnalysis.exists_dual_apply_eq_one_norm_eq_inv_infDist`
- `vault/AnalysisBase/FunctionalAnalysis/Weakly-Bounded-Normed-Space.md` — `AnalysisBase.FunctionalAnalysis.isBounded_of_forall_dual_isBounded`
- `Challenges/AnalysisBase/FunctionalAnalysis/BanachComplements.lean` — standalone Mathlib challenge with both theorem signatures
- `Challenges/AnalysisBase/FunctionalAnalysis/BanachComplements.json` — challenge configuration targeting `AnalysisBase.FunctionalAnalysis.BanachComplements`

## Omissions, Blocked Definitions, and Bibliography Notes

- None omitted: both note names correspond 1-to-1 to the 2 public theorems in `lean/AnalysisBase/FunctionalAnalysis/BanachComplements.lean`.
- No unallocated headline results and no blocked definitions.
- **Bibliography key:** `friedmanFoundationsModernAnalysis1982` currently lives in `bibliography/proposed.bib` rather than `bibliography/mfgv10_nn.bib`, so `sources` was left as `[]` on both notes.

## Checks

- `lake build Challenges.AnalysisBase.FunctionalAnalysis.BanachComplements` succeeded cleanly (only expected `sorry` and `Mathlib` module-system warnings).

## Fidelity and Vacuity Notes

- No statements are vacuous or weaker than advertised; both match Friedman Theorems 4.8.3 and 4.10.3 faithfully.
