# Task report: `LP-MAXIMAL-FUNCTION-CONTRACT`

## Summary

Authored all 3 vault notes and the full challenge module for `AnalysisBase.Lp.MaximalFunction`.

## Deliverables

### Vault notes
- `vault/AnalysisBase/Lp/Hardy-Littlewood-Weak-Type.md` (`theorem`; `hardy_littlewood_weak_type`)
- `vault/AnalysisBase/Lp/Hardy-Littlewood-Strong-Type.md` (`theorem`; `hardy_littlewood_strong_type`)
- `vault/AnalysisBase/Lp/Lebesgue-Differentiation-Theorem.md` (`theorem`; `lebesgue_differentiation_theorem`)

### Challenges
- `Challenges/AnalysisBase/Lp/MaximalFunction.lean`
- `Challenges/AnalysisBase/Lp/MaximalFunction.json`
  - Covers all 3 public theorems in `MaximalFunction.lean`:
    - `AnalysisBase.Lp.hardy_littlewood_weak_type`
    - `AnalysisBase.Lp.hardy_littlewood_strong_type`
    - `AnalysisBase.Lp.lebesgue_differentiation_theorem`

## Verification

- Ran `lake build Challenges.AnalysisBase.Lp.MaximalFunction`: succeeded with exit code 0 (only expected `sorry` and `Mathlib` module-system warnings).

## Notes

- **Omissions / blockers:** None. All 3 public theorems use only Mathlib definitions and are included in the challenge.
- **Unallocated headline results:** None.
- **Vacuity / fidelity:** All three statements match Folland (Theorems 3.17(a), 3.17(b), 3.18, 3.21) and Evans–Gariepy (Theorems 1.32, 1.33) on `EuclideanSpace ℝ (Fin d)` with `[NeZero d]`; keeping `M f` in `ℝ≥0∞` avoids `.toReal` truncation.
- **Bibliography:** Both `FollandRealAnalysis` and `evansgariepy2015` are canonical in `bibliography/mfgv10_nn.bib` and cited accordingly.
