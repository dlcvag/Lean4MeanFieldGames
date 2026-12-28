# Task Report: `GPV-STATIONARY-DENSITY-ESTIMATES`

## Summary

Formalized Chapter 7, §7.2–7.3 (printed pp. 73–75) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016) for classical `C²` spatially periodic solutions on the flat torus `𝕋ᵈ`: Lemma 7.2, Proposition 7.3, and Proposition 7.4.

## Results Stated and Proved

### `lean/MFG/StationaryExistence/CongestionDensityBounds.lean` (`MFG.StationaryExistence`)
- `congestion_u_linfty_bound` (GPV Lemma 7.2, equation (7.3), pp. 73–74): `∀ x, |u x| ≤ MV` via `PDEBase.hessian_apply_self_nonpos_of_isLocalMax` at global extrema on `𝕋ᵈ`.
- `congestion_m_unit_mass` (GPV Lemma 7.2, unit mass part, pp. 73–74): `∫_{euclideanCell d} m x dx = 1`.
- `stationary_fokker_planck_nonneg` (GPV Lemma 7.2, nonnegativity via stationary adjoint duality as in Proposition 4.3, p. 74): `∀ x, 0 ≤ m x` under an explicit stationary adjoint-solver hypothesis.
- `congestion_density_integral_identity` (GPV Proposition 7.3, equation (7.4), p. 74): exact integral identity for every `r > α`.
- `congestion_inv_density_bound` (GPV Proposition 7.3, pp. 74–75): `∃ C > 0` (quantified before `u, m, V`, explicit `C₀ = (16 * MV + 4)^(1 / (1 - α)) + 4`) such that `∀ x, 1 / m x ≤ C`.

### `lean/MFG/StationaryExistence/LogarithmicDensityBound.lean` (`MFG.StationaryExistence`)
- `logarithmic_mfg_log_density_h1_bound` (GPV Proposition 7.4, equations (7.7)–(7.8), p. 75): `∃ C > 0` (quantified before `u, m, V`, explicit `C = 2 * (MV + |Hbar|) + 1`) such that `|∫ ln m| ≤ C` and `∫ |D(ln m)|² ≤ C`.

## Reuse and Design Notes

- **Reused**: `PDEBase.hessian_apply_self_nonpos_of_isLocalMax` (`SecondOrderTest.lean`), `AnalysisBase.Domains` (`IsPeriodic`, `partialDeriv`, `euclideanCell`, `piCell`, `integrableOn_euclideanCell`, `integral_lift`), `AnalysisBase.Domains.box_gauss_green` (`BoxIntegrationByParts.lean`) for `C¹` periodic integration by parts, and Mathlib's `Real.geom_mean_le_arith_mean2_weighted` and `Real.log_le_sub_one_of_pos`.
- **New definitions**: None. All public declarations are theorems.

## Verification

- `lake build MFG.StationaryExistence.CongestionDensityBounds MFG.StationaryExistence.LogarithmicDensityBound check_axioms`: succeeded cleanly with zero style warnings.
- `lake exe check_axioms MFG.StationaryExistence.CongestionDensityBounds`: `check_axioms: OK (165 declarations)`.
- `lake exe check_axioms MFG.StationaryExistence.LogarithmicDensityBound`: `check_axioms: OK (117 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11284 declarations in 471 modules)`, `check_axioms: OK (10445 declarations)`, `coherence: 462 notes, 0 problems`).
