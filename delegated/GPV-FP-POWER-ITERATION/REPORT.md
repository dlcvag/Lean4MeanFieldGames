# Task Report: `GPV-FP-POWER-ITERATION`

## Summary

Formalized Chapter 4, §4.4.2 (printed pp. 41–43) of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016) in `lean/PDEBase/FokkerPlanck/PowerIteration.lean` (namespace `PDEBase.FokkerPlanck`). All exponent relations in (4.21)–(4.26) and Remark 4.16 were verified and hold without discrepancy.

## Results Stated and Proved

- `powerIteration_kappa_eq` (GPV (4.23), p. 42): equivalence of `1 / (q β_{n+1}) = κ / β_n + 2 (1 - κ) / (2* β_{n+1})` and `κ = (d + 2 q - d q) / (q ((θ - 1) d + 2))`.
- `powerIteration_kappa_bounds` (GPV (4.22)–(4.23), p. 42): `0 < κ < 1` under `d > 2`, `θ > 1`, `1 < q < d / (d - 2)`.
- `powerIteration_exponents_valid` (GPV (4.22), (4.23), (4.26), p. 42): `1 < p`, `d / 2 < p`, `1 < r`, `1 < 1 / (1 - κ)`, and `1 / r + (1 - κ) = 1`.
- `powerIteration_exponents_exist` (GPV Remark 4.16, p. 43): existence of `θ > 1`, `q`, `κ` satisfying (4.22), (4.23), (4.26) for `d > 2`, `p > d / 2`, `r > 2 p / (2 p - d)`.
- `fokker_planck_power_identity` (GPV Proposition 4.4 specialized to `φ(z) = z^β`, p. 41): `C¹` regularity and exact `d/dt ∫ m^β` identity.
- `fokker_planck_power_diff_ineq` (GPV Proposition 4.12, p. 41): differential inequality with explicit constants `β (β - 1) / 2` and `2 (β - 1) / β`.
- `fokker_planck_power_interpolation` (GPV (4.24), p. 42): Hölder interpolation on `euclideanCell d`.
- `fokker_planck_power_sobolev_interpolation` (GPV Lemma 4.14, p. 42): combines (4.24) with the torus Sobolev inequality hypothesis.
- `fokker_planck_power_iteration` (GPV Proposition 4.15, pp. 42–43): `∃ C > 0, ∀ t ∈ [0, T], d/dt ∫ m^{β_{n+1}} ≤ C (1 + ‖|b|²‖_{L^p}^r (∫ m^{β_n})^θ)`.

## Reuse and Hypotheses

- **Reused**: `PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation` (Proposition 4.4, `EntropyDissipation.lean`), `AnalysisBase.Domains` (`IsPeriodic`, `partialDeriv`, `euclideanCell`, `integrableOn_euclideanCell`), and Mathlib's `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` and `Real.geom_mean_le_arith_mean2_weighted`.
- **Torus Sobolev inequality (GPV Proposition 4.10)**: `AnalysisBase.Sobolev.TorusSobolevEmbedding` has the standard `W^{1,p}(𝕋ᵈ) ↪ L^{p*}(𝕋ᵈ)` embedding (`torus_sobolev_embedding_subcritical`), but not the sub-quadratic `L^r` (`0 < r < 2`) Poincaré–Sobolev inequality of GPV Proposition 4.10 needed to replace `‖m^{β_{n+1}/2}‖_{L^2}` by `∫ m = 1`. Per `TASK.md`, this single inequality is taken as an explicit hypothesis `hsob` with constant `C_S > 0` in `fokker_planck_power_sobolev_interpolation` and `fokker_planck_power_iteration`.
- **New definitions**: None. All public declarations are theorems.

## Verification

- `lake build PDEBase.FokkerPlanck.PowerIteration check_axioms`: succeeded cleanly.
- `lake exe check_axioms PDEBase.FokkerPlanck.PowerIteration`: `check_axioms: OK (186 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11252 declarations in 470 modules)`, `check_axioms: OK (10413 declarations)`, `coherence: 462 notes, 0 problems`).
