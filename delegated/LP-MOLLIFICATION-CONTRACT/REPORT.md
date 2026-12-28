# Report: LP-MOLLIFICATION-CONTRACT

## Files written

- `vault/AnalysisBase/Lp/Convolution-Support-Subset.md` — theorem note for `AnalysisBase.Lp.convolution_support_subset`
- `vault/AnalysisBase/Lp/Convolution-Uniform-Convergence-On-Compacts.md` — theorem note for `AnalysisBase.Lp.convolution_uniform_convergence_on_compacts`
- `vault/AnalysisBase/Lp/Mollifier-Tendsto-Lp.md` — theorem note for `AnalysisBase.Lp.mollifier_tendsto_lp`
- `vault/AnalysisBase/Lp/Smooth-Compact-Support-Dense-Lp.md` — theorem note for `AnalysisBase.Lp.smooth_compact_support_dense_lp`
- `Challenges/AnalysisBase/Lp/Mollification.lean` — standalone challenge declaring all four target theorems with exact copied signatures
- `Challenges/AnalysisBase/Lp/Mollification.json` — challenge configuration targeting `AnalysisBase.Lp.Mollification`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All four results from `docs/proposals/LP-MOLLIFICATION.md` are proved in `lean/AnalysisBase/Lp/Mollification.lean` and included in both the vault notes and the challenge.
- **Unlisted headline results:** None.
- **Definitions blocking a challenge:** None. All four signatures use only Mathlib definitions.
- **Missing bibliography keys:** None (`brezisFunctionalAnalysisSobolev2010` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.Lp.Mollification` — succeeded (only the expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All four statements match Brezis (2011) Chapter 4, Section 4.4: Proposition 4.18 (p. 106), Proposition 4.21 (p. 108, generalized from $C_c(\mathbb{R}^d)$ to $C(\mathbb{R}^d)$ on compact subsets $K$), Theorem 4.22 (p. 109), and Corollary 4.23 (p. 109).
- Note on `convolution_support_subset`: uses pointwise `Function.support` and topological `tsupport` rather than Brezis's essential support for $L^p$ classes, and keeps `_hp`, `_hf`, `_hg` in the signature to match Brezis's hypotheses.
- None of the statements is vacuous.
- No uncertainties.
