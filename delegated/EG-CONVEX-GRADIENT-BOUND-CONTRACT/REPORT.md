# Report: EG-CONVEX-GRADIENT-BOUND-CONTRACT

## Files written

- `vault/AnalysisBase/Convex/Convex-Local-Lipschitz-Average-Bound.md` — theorem note for `AnalysisBase.Convex.exists_const_lipschitzOnWith_average_of_convexOn`
- `vault/AnalysisBase/Convex/Convex-Local-Derivative-Average-Bound.md` — theorem note for `AnalysisBase.Convex.exists_const_norm_fderiv_le_average_of_convexOn`
- `vault/AnalysisBase/Convex/Convex-Second-Derivative-Symmetric-Nonneg.md` — theorem note for `AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn`
- `Challenges/AnalysisBase/Convex/ConvexGradientBound.lean` — standalone challenge declaring all three target theorems with exact copied signatures
- `Challenges/AnalysisBase/Convex/ConvexGradientBound.json` — challenge configuration targeting `AnalysisBase.Convex.ConvexGradientBound`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All three results from `docs/proposals/EG-CONVEX-GRADIENT-BOUND.md` are proved in `lean/AnalysisBase/Convex/ConvexGradientBound.lean` and included in both the vault notes and the challenge.
- **Unlisted headline results:** None.
- **Definitions blocking a challenge:** None. All three signatures use only Mathlib definitions.
- **Bibliography key note:** The proposal cited `evansMeasureTheoryFine2015`, whereas the canonical key in `bibliography/mfgv10_nn.bib` is `evansgariepy2015`; all three notes use the canonical key `evansgariepy2015`.

## Checks run

- `lake build Challenges.AnalysisBase.Convex.ConvexGradientBound` — succeeded (only expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All three statements match Evans and Gariepy (2015), Chapter 6, Section 6.3, Theorem 6.7(ii)–(iii), printed pp. 267–270.
- None of the statements is vacuous: `0 ≤ C` prevents `Real.toNNReal` clamping, `HasFDerivAt` avoids totalized `fderiv` in the derivative form, `ContDiff ℝ 2 f` guarantees genuine second Fréchet derivatives everywhere, and every convex function on $\mathbb{R}^n$ is continuous and integrable on closed balls of radius $r > 0$.
- No uncertainties.
