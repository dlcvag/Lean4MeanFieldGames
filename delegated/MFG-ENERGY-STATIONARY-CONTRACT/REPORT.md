# Report: `MFG-ENERGY-STATIONARY-CONTRACT`

## Summary

Created the public contract (challenge module, challenge JSON configuration, and three vault notes) for `lean/MFG/StationaryExistence/FirstOrderEnergy.lean`, with zero changes under `lean/`.

## Files Written

### Challenge
- `Challenges/MFG/StationaryExistence/FirstOrderEnergy.lean`
- `Challenges/MFG/StationaryExistence/FirstOrderEnergy.json`

All three public theorems in `MFG.StationaryExistence.FirstOrderEnergy` are included in the challenge with exact signatures copied character-for-character and `sorry` proofs:
1. `MFG.StationaryExistence.ergodicConstant_le_sSup`
2. `MFG.StationaryExistence.stationary_first_order_energy_bound`
3. `MFG.StationaryExistence.abs_ergodicConstant_le`

### Vault Notes
- `vault/MFG/StationaryExistence/Stationary-MFG-Ergodic-Constant-Upper-Bound.md` (`MFG.StationaryExistence.ergodicConstant_le_sSup`)
- `vault/MFG/StationaryExistence/Stationary-MFG-First-Order-Energy-Bound.md` (`MFG.StationaryExistence.stationary_first_order_energy_bound`)
- `vault/MFG/StationaryExistence/Stationary-MFG-Ergodic-Constant-Bound.md` (`MFG.StationaryExistence.abs_ergodicConstant_le`)

## Omissions, Unmatched Headline Results, and Blocking Definitions

- **Results left out:** None. All three proposed notes correspond to proved public theorems in `lean/MFG/StationaryExistence/FirstOrderEnergy.lean`.
- **Headline results without a note name:** None. All remaining 17 theorems in `FirstOrderEnergy.lean` are `private` helper lemmas, and there are no new definitions.
- **Definitions blocking a challenge:** None. All project definitions used in the signatures (`AnalysisBase.Domains.SmoothPeriodic`, `AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.euclideanCell`) reside in `AnalysisBase.Spec.Domains.Torus`, so `Challenges.MFG.StationaryExistence.FirstOrderEnergy` imports only `Mathlib` and `AnalysisBase.Spec.Domains.Torus`.
- **Bibliography keys:** `GPV` is present in `bibliography/mfgv10_nn.bib` and confirmed via `project.bibliography_keys`.

## Verification

- **Lean build:** `lake build Challenges.MFG.StationaryExistence.FirstOrderEnergy` succeeded with exit code 0 (only the expected `sorry` warnings and the standard `Mathlib` module-system notice; zero line-length or style warnings).
- **Python read-only validation:**
  - `project.load_notes`, `project.load_challenges`, and `project.bibliography_keys` all loaded cleanly with all three notes and the challenge registered.
  - `book.check_statement` returned `[]` (no errors) for all three notes.
  - `book.fragment` rendered all three notes cleanly, and every `[[...]]` link (`[[Smooth-Periodic-Function]]`, `[[Torus-Measure]]`) resolved to an existing note covering all project definitions in each signature.

## Vacuity, Fidelity, and Uncertainties

- **Vacuity checks:** No vacuous, false, or unintendedly weakened statements were found:
  - `SmoothPeriodic d` bundles global smoothness (`ContDiff ℝ ∞`), so all first and second `partialDeriv` calls in `hHJ`, `hFP`, and the conclusions are genuine classical derivatives and never default to `0` via `fderiv`.
  - In `ergodicConstant_le_sSup`, `V` is continuous and `ℤ^d`-periodic on the nonempty space `EuclideanSpace ℝ (Fin d)` (for all `d : ℕ`, including `d = 0`), so `Set.range V` equals the image of `[0, 1]^d` and is nonempty and bounded above; `sSup (Set.range V)` is always the genuine supremum.
  - In `stationary_first_order_energy_bound` and `abs_ergodicConstant_le`, `ContinuousOn F (Set.Ioi 0)` combined with `∀ x, 0 < m x` and continuity of `m` ensures that `F ∘ m`, `m * (F ∘ m)`, and all other integrands are continuous on `ℝ^d`, hence genuinely integrable on the bounded cell `euclideanCell d` (measure `1`).
  - All three statements have nontrivial satisfying models (e.g., `u = 0`, `m = 1`, `V = 0`, `F = 0`, `Hbar = 0`, `MV ≥ 0`, `CF ≥ 0`) for every `d ≥ 0`.
- **Differences from source (`GPV`, Section 6.1, printed pp. 62–63):** Documented in each note's `## Fidelity` section (periodic-lift representation `SmoothPeriodic d` and cell `euclideanCell d`; totalized `F : ℝ → ℝ` with continuity on `(0, ∞)`; unconstrained `ε : ℝ` in `stationary_first_order_energy_bound`; explicit constants `CF + 2 * MV` and `2 * CF + 3 * MV`; `d = 0` included).
- **Uncertainty:** `literature/` is empty in this delegated clone, so the exact `GPV` theorem numbers (Proposition 6.1, Proposition 6.3, Corollary 6.4) and printed page numbers (pp. 62–63) were taken from `docs/proposals/MFG-ENERGY-STATIONARY.md` and the module docstring rather than directly re-verified against the PDF.
