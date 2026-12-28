# Report: `MFG-SECOND-ORDER-ENERGY-CONTRACT`

## Summary

Completed the public contract for `lean/MFG/TimeDependentExistence/SecondOrderEnergy.lean` and `lean/MFG/Potential/EnergyConservation.lean` (from `MFG-SECOND-ORDER-ENERGY`) on branch `work/MFG-SECOND-ORDER-ENERGY-CONTRACT`:

- Kept the existing challenge files from the first attempt unchanged:
  - `Challenges/MFG/TimeDependentExistence/SecondOrderEnergy.lean`
  - `Challenges/MFG/TimeDependentExistence/SecondOrderEnergy.json`
  - `Challenges/MFG/Potential/EnergyConservation.lean`
  - `Challenges/MFG/Potential/EnergyConservation.json`
- Added the two vault notes corresponding to the two public headline theorems proved in those modules:
  - `vault/MFG/TimeDependentExistence/Time-Dependent-Second-Order-Energy-Bound.md` (`MFG.TimeDependentExistence.timeDependent_second_order_energy_bound`, `GPV` Proposition 6.10, p. 65)
  - `vault/MFG/Potential/Hamiltonian-Energy-Conservation.md` (`MFG.Potential.hamiltonian_energy_conservation`, `GPV` Proposition 6.14, p. 67)

## Results left out / definitions blocking challenges

- None. Each of the two proved modules has exactly one public declaration (`timeDependent_second_order_energy_bound` and `hamiltonian_energy_conservation`); all helper declarations are `private`, and no new definitions were introduced.
- Every project definition used in the two signatures (`SmoothPeriodic`, `IsPeriodic`, `partialDeriv`, `euclideanCell`) lives in `AnalysisBase.Spec.Domains.Torus` and is linked in the notes via `[[Smooth-Periodic-Function]]` and `[[Torus-Measure]]`.
- No bibliography keys are missing (`GPV` is present in `bibliography/mfgv10_nn.bib`).

## Vacuity and fidelity checks

- **`timeDependent_second_order_energy_bound`**: Joint smoothness of `u` and `m`, positivity `m > 0` on `[0, T] × ℝ^d`, and `ContDiffOn ℝ ∞ F (Ioi 0)` guarantee genuine classical derivatives (`deriv`, `partialDeriv`, `deriv F`) and genuine Bochner integrals on `[0, T]` and `euclideanCell d`. The existential constant `C > 0` is quantified before `ε`, `F`, `u`, `m`, matching `GPV`'s uniformity claim. Satisfiable for all $d \ge 0$, $T > 0$, $\epsilon \in \mathbb{R}$ (e.g., $V = 0$, $u_T = 0$, $m_0 = 1$, $F = 0$, $u = 0$, $m = 1$).
- **`hamiltonian_energy_conservation`**: Joint smoothness of `H`, `Φ`, `u`, and `m` guarantees genuine classical derivatives and genuine Bochner integrals over `euclideanCell d`, and `HasDerivAt (...) 0 t` certifies both differentiability in time and vanishing of the derivative (avoiding vacuity of `deriv = 0`). Satisfiable for all $d \ge 0$, $T \ge 0$, $\epsilon \in \mathbb{R}$ (e.g., $H = 0$, $\Phi = 0$, $u = 0$, $m = 0$). Note: $T \in \mathbb{R}$ is unconstrained, so when $T < 0$ the interval $[0, T]$ is empty.
- Nothing appears vacuous, false, or unfaithful to `GPV`.

## Verification

- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found.`
- `lake build Challenges.MFG.TimeDependentExistence.SecondOrderEnergy`: `Build completed successfully (9051 jobs)` (with only the expected `sorry` warning on the challenge target).
- `lake build Challenges.MFG.Potential.EnergyConservation`: `Build completed successfully (9051 jobs)` (with only the expected `sorry` warning on the challenge target).
