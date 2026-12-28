# Report: `MFG-ENERGY-TIME-CONTRACT`

## Summary

Completed the public contract for `lean/MFG/TimeDependentExistence/FirstOrderEnergy.lean` (from `MFG-ENERGY-TIME`) on branch `work/MFG-ENERGY-TIME-CONTRACT`:

- Kept the existing challenge files from the first attempt unchanged:
  - `Challenges/MFG/TimeDependentExistence/FirstOrderEnergy.lean`
  - `Challenges/MFG/TimeDependentExistence/FirstOrderEnergy.json`
- Added the two vault notes corresponding to the two public headline theorems proved in `MFG.TimeDependentExistence.FirstOrderEnergy`:
  - `vault/MFG/TimeDependentExistence/Value-Function-Lower-Bound.md` (`MFG.TimeDependentExistence.valueFunction_lower_bound`, `GPV` Proposition 6.2, p. 62)
  - `vault/MFG/TimeDependentExistence/Time-Dependent-First-Order-Energy-Bound.md` (`MFG.TimeDependentExistence.timeDependent_first_order_energy_bound`, `GPV` Proposition 6.6, p. 63)

## Results left out / definitions blocking challenges

- None. `lean/MFG/TimeDependentExistence/FirstOrderEnergy.lean` has exactly two public declarations (`valueFunction_lower_bound` and `timeDependent_first_order_energy_bound`); all other helper declarations in that file are `private`, and no new definitions were introduced.
- Every project definition used in the two signatures (`SmoothPeriodic`, `IsPeriodic`, `partialDeriv`, `euclideanCell`) lives in `AnalysisBase.Spec.Domains.Torus` and is linked in the notes via `[[Smooth-Periodic-Function]]` and `[[Torus-Measure]]`.
- No bibliography keys are missing (`GPV` is present in `bibliography/mfgv10_nn.bib`).

## Vacuity and fidelity checks

- **`valueFunction_lower_bound`**: Joint smoothness `ContDiff ℝ ∞ (Function.uncurry u)` guarantees that `deriv` and `partialDeriv` are genuine classical derivatives everywhere; continuity and $\mathbb{Z}^d$-periodicity of `uT` and `V` guarantee that both `sSup` expressions are suprema of nonempty bounded-above sets. Only the Hamilton–Jacobi equation, terminal condition, and positivity `m > 0` are needed, so Fokker–Planck is omitted. Satisfiable for all $d \ge 0$, $\epsilon \ge 0$, $T \ge 0$ (e.g., $u = 0$, $m = 1$, $V = 0$, $u_T = 0$, $F = 0$). Note: $T \in \mathbb{R}$ is unconstrained, so when $T < 0$ the interval $[0, T]$ is empty.
- **`timeDependent_first_order_energy_bound`**: Joint smoothness of `u` and `m`, positivity `m > 0`, and `ContinuousOn F (Set.Ioi 0)` guarantee genuine classical derivatives and genuine Bochner integrals on `[0, T]` and `euclideanCell d`. The existential constant `C > 0` is quantified before `(u, m)`, and condition `(6.4)` is quantified universally over positive unit-mass `ρ : SmoothPeriodic d`. Satisfiable for all $d \ge 0$, $\epsilon \ge 0$, $T > 0$, $C_F \ge 0$ (e.g., $V = 0$, $u_T = 0$, $m_0 = 1$, $F = 0$, $u = 0$, $m = 1$).
- Nothing appears vacuous, false, or unfaithful to `GPV`.

## Verification

- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found.`
- `lake build Challenges.MFG.TimeDependentExistence.FirstOrderEnergy`: `Build completed successfully (9051 jobs)` (with only the expected `sorry` warnings on the two challenge targets).
