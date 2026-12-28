# Task Report: `GPV-CONGESTION-FIRST-ESTIMATES`

## Summary

Formalized Chapter 9, §9.2.1 (printed pp. 86–87) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016) for classical `C^{2,1}` spatially periodic positive solutions `(u, m)` on `𝕋ᵈ × [0, T]` of the time-dependent congestion MFG system (9.3)–(9.4): Propositions 9.6 and 9.7, Corollary 9.8, Proposition 9.9, and Proposition 9.10.

## Results Stated and Proved

### `lean/MFG/TimeDependentExistence/CongestionBounds.lean` (`MFG.TimeDependentExistence`)
- `congestion_mass_and_value_lower_bound` (GPV Proposition 9.6, p. 86): `∫ m(x, t) dx = 1` (via `PDEBase.FokkerPlanck.fokker_planck_mass_conservation`) and `-MuT ≤ u(x, t)` for all `x` and `t ∈ [0, T]`.
- `congestion_value_upper_bound` (GPV Proposition 9.7, p. 86): `u(x, t) ≤ MuT` for all `x` and `t ∈ [0, T]`.
- `congestion_value_linfty_bound` (GPV Corollary 9.8, p. 86): `|u(x, t)| ≤ MuT` for all `x` and `t ∈ [0, T]`.

### `lean/MFG/TimeDependentExistence/CongestionIntegralBounds.lean` (`MFG.TimeDependentExistence`)
- `congestion_spacetime_grad_inv_density_bound` (GPV Proposition 9.9, equations (9.5)–(9.6), pp. 86–87): `∃ C > 0` (explicit `C = 2 * γ * MuT + 1`, quantified before the solution) such that `∫_0^T ∫ |Du|^γ / m^ᾱ dx dt ≤ C`.
- `congestion_spacetime_grad_weighted_density_bound` (GPV Proposition 9.10, p. 87): `∃ C > 0` (explicit `C = 2 * γ / (γ - 1) * MuT + 1`, quantified before the solution) such that `∫_0^T ∫ |Du|^γ m^(1 - ᾱ) dx dt ≤ C`.

## Finding on Exponent Range

- On printed p. 86, GPV writes `1 ≤ γ < 2` and `0 < α < 1` with `ᾱ = (γ - 1) α`. Propositions 9.6, 9.7, Corollary 9.8, and Proposition 9.9 hold for all `1 ≤ γ < 2`. However, Proposition 9.10 relies on `1 / γ + 1 / γ' = 1`, i.e., `1 - 1 / γ = (γ - 1) / γ > 0`, which fails at `γ = 1` (where the LHS of the energy identity vanishes identically). Proposition 9.10 is therefore stated with `1 < γ < 2`.

## Reuse and Design Notes

- **Reused**: `PDEBase.FokkerPlanck.fokker_planck_mass_conservation` (`ClassicalBasics.lean`), `PDEBase.hessian_apply_self_nonpos_of_isLocalMax` (`SecondOrderTest.lean`), `AnalysisBase.Domains` (`IsPeriodic`, `partialDeriv`, `euclideanCell`, `piCell`, `integrableOn_euclideanCell`, `integral_lift`), and `AnalysisBase.Domains.box_gauss_green` (`BoxIntegrationByParts.lean`).
- **New definitions**: None. All public declarations are theorems.

## Verification

- `lake build MFG.TimeDependentExistence.CongestionBounds MFG.TimeDependentExistence.CongestionIntegralBounds check_axioms`: succeeded cleanly with zero style warnings.
- `lake exe check_axioms MFG.TimeDependentExistence.CongestionBounds`: `check_axioms: OK (148 declarations)`.
- `lake exe check_axioms MFG.TimeDependentExistence.CongestionIntegralBounds`: `check_axioms: OK (180 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11261 declarations in 471 modules)`, `check_axioms: OK (10422 declarations)`, `coherence: 462 notes, 0 problems`).
