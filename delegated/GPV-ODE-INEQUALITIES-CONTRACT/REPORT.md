# Report: GPV-ODE-INEQUALITIES-CONTRACT

## Notes and Challenges Written

Wrote all three vault notes under `vault/AnalysisBase/TimeSpaces/` and the matching challenge module covering all eight proved theorems in `lean/AnalysisBase/TimeSpaces/DifferentialInequalities.lean`:

- [Non-autonomous.md](~/WorkLocal/lean4mfg/delegated/GPV-ODE-INEQUALITIES-CONTRACT/vault/AnalysisBase/TimeSpaces/Non-autonomous.md) → `le_of_hasDerivWithinAt_mul_add`, `le_of_hasDerivWithinAt_rpow_le_of_le_one`
- [Single-step.md](~/WorkLocal/lean4mfg/delegated/GPV-ODE-INEQUALITIES-CONTRACT/vault/AnalysisBase/TimeSpaces/Single-step.md) → `le_of_hasDerivWithinAt_one_add_mul_rpow`, `iterated_le_of_hasDerivWithinAt_one_add_mul_rpow`, `iterated_le_of_hasDerivWithinAt_const_mul_rpow`
- [Short-time.md](~/WorkLocal/lean4mfg/delegated/GPV-ODE-INEQUALITIES-CONTRACT/vault/AnalysisBase/TimeSpaces/Short-time.md) → `le_of_hasDerivWithinAt_one_add_rpow_short_time`, `le_of_hasDerivWithinAt_rpow_le_short_time`, `le_of_integral_rpow_le_short_time`
- [DifferentialInequalities.lean](~/WorkLocal/lean4mfg/delegated/GPV-ODE-INEQUALITIES-CONTRACT/Challenges/AnalysisBase/TimeSpaces/DifferentialInequalities.lean) & [DifferentialInequalities.json](~/WorkLocal/lean4mfg/delegated/GPV-ODE-INEQUALITIES-CONTRACT/Challenges/AnalysisBase/TimeSpaces/DifferentialInequalities.json) (all 8 targets).

## Results Left Out / Blocked Definitions / Note-Name Observations

- No result was left out and no definition blocked the challenge (all 8 theorems use only Mathlib).
- Note that the script-generated note filenames (`Non-autonomous.md`, `Single-step.md`, `Short-time.md`) are truncated prefixes of the section headings in `docs/proposals/GPV-ODE-INEQUALITIES.md`. All eight theorems were grouped cleanly into those three allowed files. If the owner later wishes to split them into individual notes, suggested names are:
  - `Non-Autonomous-Linear-Gronwall` (`le_of_hasDerivWithinAt_mul_add`)
  - `Sublinear-Differential-Gronwall` (`le_of_hasDerivWithinAt_rpow_le_of_le_one`)
  - `Single-Step-Weighted-Differential-Bound` (`le_of_hasDerivWithinAt_one_add_mul_rpow`)
  - `Iterated-Weighted-Differential-Bound` (`iterated_le_of_hasDerivWithinAt_one_add_mul_rpow`)
  - `Iterated-Constant-Drift-Differential-Bound` (`iterated_le_of_hasDerivWithinAt_const_mul_rpow`)
  - `Short-Time-Bernoulli-One-Add-Bound` (`le_of_hasDerivWithinAt_one_add_rpow_short_time`)
  - `Short-Time-Superlinear-Differential-Bound` (`le_of_hasDerivWithinAt_rpow_le_short_time`)
  - `Short-Time-Superlinear-Bihari-Integral-Bound` (`le_of_integral_rpow_le_short_time`)

## Build Verification

- `lake build Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities`: succeeded (9050 jobs, only expected `sorry` warnings and standard `imports Mathlib` notice).

## Vacuity, Fidelity, and Uncertainties

- **Vacuity & Fidelity:** Every differential hypothesis uses `HasDerivWithinAt` on `Icc 0 T` (never bare `deriv`), integrability/continuity is explicit wherever integrals appear, and all denominators and power bases are strictly positive or non-negative.
- **Sources:** `GPV` is present in `bibliography/mfgv10_nn.bib`.
- **Uncertainties:** None.
