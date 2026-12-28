# Report: INTERVAL-SOBOLEV-CALCULUS-CONTRACT

## Files written

- `vault/AnalysisBase/Sobolev/Interval-Sobolev-Product-Rule.md` — theorem note for `AnalysisBase.Sobolev.interval_sobolev_product_rule`
- `vault/AnalysisBase/Sobolev/Interval-Sobolev-Chain-Rule.md` — theorem note for `AnalysisBase.Sobolev.interval_sobolev_chain_rule`
- `vault/AnalysisBase/Sobolev/Interval-Sobolev-Zero-Boundary.md` — theorem note for `AnalysisBase.Sobolev.interval_sobolev_zero_boundary`
- `Challenges/AnalysisBase/Sobolev/IntervalCalculus.lean` — standalone challenge declaring all three target theorems with exact copied signatures
- `Challenges/AnalysisBase/Sobolev/IntervalCalculus.json` — challenge configuration targeting `AnalysisBase.Sobolev.IntervalCalculus`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All three results from `docs/proposals/INTERVAL-SOBOLEV-CALCULUS.md` are proved in `lean/AnalysisBase/Sobolev/IntervalCalculus.lean` and included in both the vault notes and the challenge.
- **Unlisted headline results:** None.
- **Definitions blocking a challenge:** None. All three signatures use only Mathlib definitions.
- **Missing bibliography keys:** None (`brezisFunctionalAnalysisSobolev2010` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.Sobolev.IntervalCalculus` — succeeded (only the expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All three statements match Brezis (2011) Corollaries 8.10–8.11 (p. 215) and Theorem 8.12 (p. 217) specialized to a bounded open interval $(a, b)$ with $a < b$, with the chain rule omitting $G(0) = 0$ as noted in Brezis footnote 9 (p. 215).
- None of the statements is vacuous: all integrals are over integrable functions on $(a, b)$ (or subintervals of $[a, b]$), all derivatives `deriv φ` and `deriv G` are applied to `ContDiff ℝ 1` functions, and continuous representatives always exist for $W^{1,p}(a, b)$ functions.
- No uncertainties.
