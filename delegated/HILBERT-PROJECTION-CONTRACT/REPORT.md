# Report: HILBERT-PROJECTION-CONTRACT

## Files written

- `vault/AnalysisBase/FunctionalAnalysis/Hilbert-Uniformly-Convex-Reflexive.md` — theorem note for `AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive`
- `vault/AnalysisBase/FunctionalAnalysis/Projection-Convex-Nonexpansive.md` — theorem note for `AnalysisBase.FunctionalAnalysis.projection_convex_nonexpansive`
- `vault/AnalysisBase/FunctionalAnalysis/Lax-Milgram-Energy-Minimizer.md` — theorem note for `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer`
- `Challenges/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean` — standalone challenge declaring all three target theorems with exact copied signatures
- `Challenges/AnalysisBase/FunctionalAnalysis/HilbertProjection.json` — challenge configuration targeting `AnalysisBase.FunctionalAnalysis.HilbertProjection`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All three results from `docs/proposals/HILBERT-PROJECTION.md` are proved in `lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean` and included in both the vault notes and the challenge.
- **Unlisted headline results:** None.
- **Definitions blocking a challenge:** None. All three signatures use only Mathlib definitions (`UniformConvexSpace`, `NormedSpace.inclusionInDoubleDual`, `Set.Nonempty`, `IsClosed`, `Convex`, `IsCoercive`, `StrongDual`).
- **Missing bibliography keys:** None (`brezisFunctionalAnalysisSobolev2010` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.FunctionalAnalysis.HilbertProjection` — succeeded (only the expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All three statements match Brezis (2011) Propositions 5.1 (p. 132), 5.3 (p. 134), and Corollary 5.8 (p. 140, symmetric case), and none is vacuous.
- Minor note on `projection_convex_nonexpansive`: the hypotheses `_hKne : K.Nonempty` and `_hKc : IsClosed K` are present in the signature (and unused in the proof, since the minimizers `u₁, u₂ ∈ K` are assumed given), matching Brezis's Proposition 5.3 setting.
- No uncertainties.
