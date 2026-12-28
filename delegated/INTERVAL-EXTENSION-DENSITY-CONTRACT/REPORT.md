# Task report: `INTERVAL-EXTENSION-DENSITY-CONTRACT`

## Summary

Authored all 3 vault notes and the full challenge module for `AnalysisBase.Sobolev.IntervalExtension`.

## Deliverables

### Vault notes
- `vault/AnalysisBase/Sobolev/Interval-Sobolev-Extension.md` (`theorem`; `interval_sobolev_extension`, `interval_sobolev_extension_reflection`)
- `vault/AnalysisBase/Sobolev/Interval-Sobolev-Cutoff-Product.md` (`theorem`; `interval_sobolev_cutoff_product`)
- `vault/AnalysisBase/Sobolev/Interval-Sobolev-Density.md` (`theorem`; `interval_sobolev_density`)

### Challenges
- `Challenges/AnalysisBase/Sobolev/IntervalExtension.lean`
- `Challenges/AnalysisBase/Sobolev/IntervalExtension.json`
  - Covers all 4 public theorems in `IntervalExtension.lean`:
    - `AnalysisBase.Sobolev.interval_sobolev_cutoff_product`
    - `AnalysisBase.Sobolev.interval_sobolev_extension_reflection`
    - `AnalysisBase.Sobolev.interval_sobolev_extension`
    - `AnalysisBase.Sobolev.interval_sobolev_density`

## Verification

- Ran `lake build Challenges.AnalysisBase.Sobolev.IntervalExtension`: succeeded with exit code 0 (only expected `sorry` and `Mathlib` module-system warnings).

## Notes

- **Omissions / blockers:** None. All 4 public theorems use only Mathlib definitions and are included in the challenge.
- **Unallocated headline results:** None.
- **Vacuity / fidelity:** All three notes match Brezis Section 8.2 (Lemma 8.3, Theorem 8.6, Theorem 8.7) restricted to bounded open intervals `(a, b)` with inline `W^{1,p}` hypotheses; non-vacuity of all integrals and norms is verified.
- **Bibliography:** `brezisFunctionalAnalysisSobolev2010` is canonical in `bibliography/mfgv10_nn.bib` and cited in all three notes.
