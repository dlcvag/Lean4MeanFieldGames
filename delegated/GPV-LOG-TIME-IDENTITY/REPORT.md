# Task Report: `GPV-LOG-TIME-IDENTITY`

## Summary

Formalized Chapter 9, §9.1, Lemma 9.1 (printed p. 83) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016) in `lean/MFG/TimeDependentExistence/LogarithmicIdentity.lean` (namespace `MFG.TimeDependentExistence`), together with the underlying `1 / m` dissipation inequality from Proposition 4.5, equation (4.7) (printed p. 36).

## Results Stated and Proved

- `fokker_planck_inv_density_deriv_le` (GPV Proposition 4.5, equation (4.7), p. 36): for a `C^{2,1}` spatially periodic positive Fokker–Planck solution `m` on `ℝ^d × [0, T]` and `t ∈ (0, T)`, `HasDerivAt (fun s => ∫ x in euclideanCell d, (m (x, s))⁻¹) d' t` with `d' ≤ (∫ ‖b(x, t)‖² / m(x, t) dx) - (∫ ‖∇m(x, t)‖² / m(x, t)³ dx)`.
- `logarithmic_mfg_log_inv_density_deriv_le` (GPV Lemma 9.1, p. 83): for `1 < γ` and drift `b(x, t) = -‖∇u(x, t)‖^(γ - 2) • ∇u(x, t)` with `‖∇u(·, t)‖² ≤ M_grad` (`0 ≤ M_grad`), `HasDerivAt (fun s => Real.log (∫ x in euclideanCell d, (m (x, s))⁻¹)) d' t` with `d' ≤ M_grad ^ (γ - 1)` (explicit constant `C = 1` and no additive constant needed).

## Reuse and Design Notes

- **Reused**: `PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation` (`EntropyDissipation.lean`) specialized to `φ(z) = z⁻¹` on `(0, ∞)`, and `AnalysisBase.Domains` (`IsPeriodic`, `partialDeriv`, `euclideanCell`, `integrableOn_euclideanCell`, `integral_lift`).
- **New definitions**: None. All public declarations are theorems.

## Verification

- `lake build MFG.TimeDependentExistence.LogarithmicIdentity check_axioms`: succeeded cleanly with zero style warnings.
- `lake exe check_axioms MFG.TimeDependentExistence.LogarithmicIdentity`: `check_axioms: OK (157 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11223 declarations in 470 modules)`, `check_axioms: OK (10384 declarations)`, `coherence: 462 notes, 0 problems`).
