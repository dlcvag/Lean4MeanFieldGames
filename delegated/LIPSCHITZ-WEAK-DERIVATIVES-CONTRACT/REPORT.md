# Report: LIPSCHITZ-WEAK-DERIVATIVES-CONTRACT

## Files written

- `vault/AnalysisBase/Sobolev/Lipschitz-Weak-Gradient.md` — theorem note for `AnalysisBase.Sobolev.lipschitz_weak_gradient`
- `vault/AnalysisBase/Sobolev/Bounded-Weak-Gradient-Lipschitz.md` — theorem note for `AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz`
- `vault/AnalysisBase/Sobolev/Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient.md` — theorem note for `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient`
- `Challenges/AnalysisBase/Sobolev/LipschitzWeak.lean` — standalone challenge declaring all three target theorems with exact copied signatures
- `Challenges/AnalysisBase/Sobolev/LipschitzWeak.json` — challenge configuration targeting `AnalysisBase.Sobolev.LipschitzWeak`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All three results from `docs/proposals/LIPSCHITZ-WEAK-DERIVATIVES.md` are proved in `lean/AnalysisBase/Sobolev/LipschitzWeak.lean` and included in both the vault notes and the challenge.
- **Unlisted headline results:** None.
- **Definitions blocking a challenge:** None. All three signatures use only Mathlib definitions.
- **Missing bibliography keys:** None (`evansgariepy2015` and `evansPartialDifferentialEquations2010` are both present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.Sobolev.LipschitzWeak` — succeeded (only the expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All three statements match Evans and Gariepy (2015) §4.2.3 Theorem 4.5 (pp. 155–156) and Evans (2010) §5.8.2 Theorem 4 and its Remark (pp. 294–295).
- None of the statements is vacuous: `lipschitz_weak_gradient` explicitly asserts `∀ᵐ x ∂volume, DifferentiableAt ℝ u x`, all test functions `φ` are `ContDiff ℝ 1` with compact support (and `tsupport φ ⊆ U` in the local theorem), and `u` and `g` are locally integrable, so all integrals are genuine Lebesgue integrals and `fderiv` is never used on non-differentiable points in a vacuous way.
- No uncertainties.
