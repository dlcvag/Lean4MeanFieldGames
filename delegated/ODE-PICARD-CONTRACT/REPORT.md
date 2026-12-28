# Report: ODE-PICARD-CONTRACT

## Files written

- `vault/AnalysisBase/TimeSpaces/Global-Cauchy-Lipschitz.md` — theorem note for `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz`
- `vault/AnalysisBase/TimeSpaces/Gronwall-Integral-Form.md` — theorem note for `AnalysisBase.TimeSpaces.gronwall_integral_le`
- `vault/AnalysisBase/TimeSpaces/Lipschitz-Flow-Stability.md` — theorem note for `AnalysisBase.TimeSpaces.lipschitz_flow_stability`
- `Challenges/AnalysisBase/TimeSpaces/CauchyLipschitz.lean` — standalone challenge declaring all three target theorems with exact copied signatures
- `Challenges/AnalysisBase/TimeSpaces/CauchyLipschitz.json` — challenge configuration targeting `AnalysisBase.TimeSpaces.CauchyLipschitz`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All three results from `docs/proposals/ODE-PICARD.md` are proved in `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean` and included in both the vault notes and the challenge.
- **Unlisted headline results:** None.
- **Definitions blocking a challenge:** None. All three signatures use only Mathlib definitions.
- **Missing bibliography keys:** None (`brezisFunctionalAnalysisSobolev2010` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz` — succeeded (only the expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All three statements match Brezis (2011) §7.2 Theorem 7.3 and its uniqueness/stability estimates (printed pp. 184–185).
- None of the statements is vacuous: `HasDerivWithinAt` certifies genuine differentiability along `[0, +∞)`, `ContinuousOn φ (Icc a b)` guarantees interval integrability in `gronwall_integral_le`, and uniqueness is stated via `EqOn v u (Ici 0)`.
- No uncertainties.
