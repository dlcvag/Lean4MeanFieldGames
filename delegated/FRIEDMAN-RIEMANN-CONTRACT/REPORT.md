# Task report: `FRIEDMAN-RIEMANN-CONTRACT`

## Summary

Authored both vault notes and the full challenge module for `AnalysisBase.Lp.RiemannLebesgue`.

## Deliverables

### Vault notes
- `vault/AnalysisBase/Lp/Riemann-Integral-Eq-Lebesgue-Integral.md` (`theorem`; `integrableOn_and_integral_eq_of_riemannIntegrable`)
- `vault/AnalysisBase/Lp/Lebesgue-Criterion-Riemann-Integrability.md` (`theorem`; `riemannIntegrable_iff_continuousWithinAt_ae`)

### Challenges
- `Challenges/AnalysisBase/Lp/RiemannLebesgue.lean`
- `Challenges/AnalysisBase/Lp/RiemannLebesgue.json`
  - Covers all 7 public theorems in `RiemannLebesgue.lean`:
    - `AnalysisBase.Lp.isBounded_image_Icc_of_boxIntegrable_riemann`
    - `AnalysisBase.Lp.continuousWithinAt_ae_of_boxIntegrable_riemann`
    - `AnalysisBase.Lp.boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae`
    - `AnalysisBase.Lp.integrableOn_and_boxIntegral_eq_of_riemannIntegrable`
    - `AnalysisBase.Lp.integrableOn_and_integral_eq_of_riemannIntegrable`
    - `AnalysisBase.Lp.riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae`
    - `AnalysisBase.Lp.riemannIntegrable_iff_continuousWithinAt_ae`

## Verification

- Ran `lake build Challenges.AnalysisBase.Lp.RiemannLebesgue`: succeeded with exit code 0 (only expected `sorry` and `Mathlib` module-system warnings).

## Notes

- **Omissions / blockers:** None. All 7 public theorems use only Mathlib definitions and are included in the challenge.
- **Companion public theorems without dedicated notes:** The 5 box-level and unconditional companion theorems (`isBounded_image_Icc_of_boxIntegrable_riemann`, `continuousWithinAt_ae_of_boxIntegrable_riemann`, `boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae`, `integrableOn_and_boxIntegral_eq_of_riemannIntegrable`, `riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae`) are included in the challenge; if dedicated notes are ever wanted for the box-level generalizations, suggested names would be `Box-Lebesgue-Criterion-Riemann-Integrability.md` and `Box-Riemann-Integral-Eq-Lebesgue-Integral.md`.
- **Vacuity / fidelity:** Both one-dimensional theorems faithfully formalize Friedman Theorems 2.11.1 and 2.11.2 (p. 62) via Mathlib's `BoxIntegral` API on `[a, b]` (`a < b`), with non-vacuity verified.
- **Bibliography:** `friedmanFoundationsModernAnalysis1982` is currently in `bibliography/proposed.bib` rather than `bibliography/mfgv10_nn.bib`, so `sources` is left as `[]` in both notes.
