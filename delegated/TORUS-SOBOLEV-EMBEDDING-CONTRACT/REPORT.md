# Report: TORUS-SOBOLEV-EMBEDDING-CONTRACT

## Files written

### `AnalysisBase.Lp.IntermediateConvergence` (`vault/AnalysisBase/Lp/`)
- `vault/AnalysisBase/Lp/Lp-Intermediate-Convergence-Sub.md` — `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le`
- `vault/AnalysisBase/Lp/Lp-Intermediate-Convergence.md` — `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le`
- `Challenges/AnalysisBase/Lp/IntermediateConvergence.lean`
- `Challenges/AnalysisBase/Lp/IntermediateConvergence.json`

### `AnalysisBase.Sobolev.TorusSobolevEmbedding` (`vault/AnalysisBase/Sobolev/`)
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Exponent-Monotonicity.md` — `AnalysisBase.Sobolev.torus_sobolev_mono_exponent`
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Embedding-Subcritical.md` — `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical`
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Embedding-Subcritical-Le.md` — `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical_le`
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Embedding-Critical-Supercritical.md` — `AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim`
- `vault/AnalysisBase/Sobolev/Torus-Sobolev-Embedding-One-Dimensional.md` — `AnalysisBase.Sobolev.torus_sobolev_embedding_dim_one`
- `Challenges/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean`
- `Challenges/AnalysisBase/Sobolev/TorusSobolevEmbedding.json`

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None of the 7 proposed results from `docs/proposals/TORUS-SOBOLEV-EMBEDDING.md` were left out; all 7 have notes and are included in their respective challenges.
- **Additional public declarations without note names:** `lean/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean` also declares the operator-level helper `AnalysisBase.Sobolev.monoExponent` and its three accessor lemmas (`norm_monoExponent_le`, `value_monoExponent`, `gradient_monoExponent`), which the proposal explicitly treats as library-caller API rather than separate proposed notes. If notes were later desired, suggested names would be `Torus-Sobolev-Mono-Exponent-Operator` (for `monoExponent` and its lemmas).
- **Definitions blocking a challenge:** None for the 7 headline theorems (all use only Mathlib and `AnalysisBase.Spec.Sobolev.Torus`).
- **Missing bibliography keys:** None (`brezisFunctionalAnalysisSobolev2010` is present in `bibliography/mfgv10_nn.bib`).

## Checks run

- `lake build Challenges.AnalysisBase.Lp.IntermediateConvergence` — succeeded (only expected `sorry` warnings and standard `Mathlib` module-system warning).
- `lake build Challenges.AnalysisBase.Sobolev.TorusSobolevEmbedding` — succeeded (only expected `sorry` warnings and standard `Mathlib` module-system warning).

## Fidelity, vacuity, and uncertainties

- All 7 statements match Brezis (2011) Exercise 4.16 (p. 119), §9.1 (p. 264), Theorem 8.8 (p. 212), Theorem 9.9 & Corollaries 9.10–9.11, 9.14 (pp. 278–284) adapted to $\mathbb{T}^d$.
- Checked non-vacuity of `d * p / (d - p)` in `ℝ≥0∞` under `1 ≤ p < d` (no truncated-subtraction or division-by-zero collapse) and of `eLpNorm` interpolation under `C ≠ ⊤`.
- No uncertainties.
