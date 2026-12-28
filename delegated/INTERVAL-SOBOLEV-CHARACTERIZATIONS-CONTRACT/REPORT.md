# Task report: `INTERVAL-SOBOLEV-CHARACTERIZATIONS-CONTRACT`

## Summary

Authored all 3 vault notes and the full challenge module for `AnalysisBase.Sobolev.IntervalCharacterizations`.

## Deliverables

### Vault notes
- `vault/AnalysisBase/Sobolev/Interval-Sobolev-Duality-Characterization.md` (`theorem`; `interval_sobolev_duality_characterization`)
- `vault/AnalysisBase/Sobolev/Line-Sobolev-Translation-Characterization.md` (`theorem`; `line_sobolev_translation_characterization`)
- `vault/AnalysisBase/Sobolev/Line-Convolution-Weak-Derivative.md` (`theorem`; `line_convolution_weak_derivative`)

### Challenges
- `Challenges/AnalysisBase/Sobolev/IntervalCharacterizations.lean`
- `Challenges/AnalysisBase/Sobolev/IntervalCharacterizations.json`
  - Covers all 3 public theorems in `IntervalCharacterizations.lean`:
    - `AnalysisBase.Sobolev.interval_sobolev_duality_characterization`
    - `AnalysisBase.Sobolev.line_convolution_weak_derivative`
    - `AnalysisBase.Sobolev.line_sobolev_translation_characterization`

## Verification

- Ran `lake build Challenges.AnalysisBase.Sobolev.IntervalCharacterizations`: succeeded with exit code 0 (only expected `sorry` and `Mathlib` module-system warnings).

## Notes

- **Omissions / blockers:** None. All 3 public theorems use only Mathlib definitions and are included in the challenge.
- **Unallocated headline results:** None.
- **Vacuity / fidelity:** All three statements match Brezis Section 8.2 (Proposition 8.3, Lemma 8.4, Proposition 8.5) with explicit norm bounds and non-vacuity checks (including explicit `ConvolutionExistsAt` a.e. in Lemma 8.4).
- **Bibliography:** `brezisFunctionalAnalysisSobolev2010` is canonical in `bibliography/mfgv10_nn.bib` and cited in all three notes.
