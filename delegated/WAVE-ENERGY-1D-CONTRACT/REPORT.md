# Report: WAVE-ENERGY-1D-CONTRACT

## Notes and challenges written

### Vault notes (`vault/PDEBase/Hyperbolic/`)
- `Wave-Uniqueness-Interval.md` (`theorem`, `PDEBase.Hyperbolic.wave_unique_interval`, no `challenge`)
- `Wave-Finite-Propagation-One-Dimensional.md` (`theorem`, `PDEBase.Hyperbolic.wave_finite_propagation`, no `challenge`)

### Challenge files
- **None created.** `Challenges/PDEBase/Hyperbolic/WaveEnergy.{lean,json}` was not created because both public theorems in `lean/PDEBase/Hyperbolic/WaveEnergy.lean` depend on definitions outside `Spec/` and `Interface/` (and `tools/lean/CheckChallenge.lean` rejects empty `theorem_names`).

## Definitions blocking challenges and unlisted public declarations

Two public definitions in `lean/PDEBase/Hyperbolic/WaveEnergy.lean` live outside `Spec/` and `Interface/` and also had no note names in `TASK.md`:
1. `PDEBase.Hyperbolic.waveDx` (suggested note name: `Wave-Spatial-Partial-Derivative`) — blocks both `wave_unique_interval` and `wave_finite_propagation`
2. `PDEBase.Hyperbolic.waveDt` (suggested note name: `Wave-Time-Partial-Derivative`) — blocks both `wave_unique_interval` and `wave_finite_propagation`

Note: because `waveDx` and `waveDt` have no vault notes, `tools/coherence.py` will also flag that `wave_unique_interval` and `wave_finite_propagation` depend on local definitions without notes until `waveDx` and `waveDt` are either moved to `Spec/` with notes (or inlined in the signatures).

## Results left out / build verification

- **Results left out from notes:** None of the two proposed theorem notes were left out.
- **Results left out from challenges:** Both `wave_unique_interval` and `wave_finite_propagation`, blocked by `waveDx` and `waveDt`.
- **Challenge modules built:** None (no challenge module was created).

## Vacuity, fidelity, and uncertainties

- **Vacuity:** Neither theorem is vacuous:
  - Both have satisfiable hypotheses (e.g., $a = 0$, $b = 1$, $T = 1$, $u = v \equiv 0$, and $x_0 = 0$, $t_0 = 1$, $u \equiv 0$).
  - Positive interval lengths (`a < b`, `0 < T`) and the closed half-space `ℝ × [0, ∞)` satisfy `UniqueDiffOn`, so `ContDiffOn ℝ 2` guarantees that `waveDx` and `waveDt` (and their iterates) are genuine classical partial derivatives, never Mathlib's default zero.
  - No integrals or divisions appear in either signature.
- **Fidelity differences from Evans (2010), §2.4.3, Theorems 5–6 (pp. 82–84):**
  - Both theorems specialize Evans's $n$-dimensional statements to $n = 1$.
  - `wave_unique_interval` states equal forcing and traces directly for two $C^2([a, b] \times [0, T])$ functions rather than introducing named forcing/data functions $f, g, h$.
- **Uncertainties:** None.
