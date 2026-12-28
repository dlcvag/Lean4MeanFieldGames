# Report: WAVE-1D-COMPLEMENTS-CONTRACT

## Notes and challenges written

### Vault notes (`vault/PDEBase/Hyperbolic/`)
- `Wave-Half-Line-Formula.md` (`definition`, `PDEBase.Hyperbolic.waveHalfLine`, no `challenge`)
- `Wave-Half-Line-Integrable.md` (`theorem`, `PDEBase.Hyperbolic.waveHalfLine_intervalIntegrable`, `challenge: "Challenges.PDEBase.Hyperbolic.WaveHalfLine"`)
- `Wave-Half-Line-Regularity.md` (`theorem`, `PDEBase.Hyperbolic.waveHalfLine_contDiffOn`, no `challenge`)
- `Wave-Half-Line-Equation.md` (`theorem`, `PDEBase.Hyperbolic.waveHalfLine_wave`, no `challenge`)
- `Wave-Half-Line-Boundary.md` (`theorem`, `PDEBase.Hyperbolic.waveHalfLine_boundary`, no `challenge`)
- `Wave-Half-Line-Initial-Value.md` (`theorem`, `PDEBase.Hyperbolic.waveHalfLine_tendsto`, no `challenge`)
- `Wave-Half-Line-Initial-Velocity.md` (`theorem`, `PDEBase.Hyperbolic.waveHalfLine_tendsto_deriv`, no `challenge`)
- `Wave-Duhamel-Formula-1D.md` (`definition`, `PDEBase.Hyperbolic.waveDuhamel`, no `challenge`)
- `Wave-Duhamel-Integrable-1D.md` (`theorem`, `PDEBase.Hyperbolic.waveDuhamel_intervalIntegrable`, `challenge: "Challenges.PDEBase.Hyperbolic.WaveDuhamel"`)
- `Wave-Duhamel-Regularity-1D.md` (`theorem`, `PDEBase.Hyperbolic.waveDuhamel_contDiffOn`, no `challenge`)
- `Wave-Duhamel-Equation-1D.md` (`theorem`, `PDEBase.Hyperbolic.waveDuhamel_wave`, no `challenge`)
- `Wave-Duhamel-Initial-Value-1D.md` (`theorem`, `PDEBase.Hyperbolic.waveDuhamel_tendsto`, no `challenge`)
- `Wave-Duhamel-Initial-Velocity-1D.md` (`theorem`, `PDEBase.Hyperbolic.waveDuhamel_tendsto_deriv`, no `challenge`)

### Challenge files (`Challenges/PDEBase/Hyperbolic/`)
- `Challenges/PDEBase/Hyperbolic/WaveHalfLine.lean` and `.json` (target: `PDEBase.Hyperbolic.waveHalfLine_intervalIntegrable`)
- `Challenges/PDEBase/Hyperbolic/WaveDuhamel.lean` and `.json` (target: `PDEBase.Hyperbolic.waveDuhamel_intervalIntegrable`)

## Definitions blocking challenges and results left out of challenges

Two public definitions live outside `Spec/` and `Interface/`:
1. `PDEBase.Hyperbolic.waveHalfLine` (in `lean/PDEBase/Hyperbolic/WaveHalfLine.lean`) — blocks five theorems from `Challenges/PDEBase/Hyperbolic/WaveHalfLine.lean`:
   - `waveHalfLine_contDiffOn`
   - `waveHalfLine_wave`
   - `waveHalfLine_boundary`
   - `waveHalfLine_tendsto`
   - `waveHalfLine_tendsto_deriv`
2. `PDEBase.Hyperbolic.waveDuhamel` (in `lean/PDEBase/Hyperbolic/WaveDuhamel.lean`) — blocks four theorems from `Challenges/PDEBase/Hyperbolic/WaveDuhamel.lean`:
   - `waveDuhamel_contDiffOn`
   - `waveDuhamel_wave`
   - `waveDuhamel_tendsto`
   - `waveDuhamel_tendsto_deriv`

Those nine theorem notes were written without a `challenge` field. Moving `waveHalfLine` and `waveDuhamel` into `Spec/` will allow all eleven theorems to be included in their respective challenges.

## Results left out from notes / unlisted headline results

- **Results left out from notes:** None. All thirteen proposed declarations exist in the two modules and received notes.
- **Unlisted headline results:** None. Neither module declares any other public theorems or definitions.

## Build verification

- Built `Challenges.PDEBase.Hyperbolic.WaveHalfLine` via `lake build Challenges.PDEBase.Hyperbolic.WaveHalfLine`: succeeded with only the expected `sorry` warning.
- Built `Challenges.PDEBase.Hyperbolic.WaveDuhamel` via `lake build Challenges.PDEBase.Hyperbolic.WaveDuhamel`: succeeded with only the expected `sorry` warning.
- Verified character-for-character equality between the challenge signatures and the production signatures.

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the thirteen declarations are vacuous:
  - Hypotheses are satisfiable (e.g., $g \equiv 0$, $h \equiv 0$, $f \equiv 0$).
  - `waveHalfLine_intervalIntegrable` and `waveDuhamel_intervalIntegrable` certify that all interval integrals in `waveHalfLine` and `waveDuhamel` are genuinely integrable on their domains.
  - Compatibility condition `derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0` uses `Ici 0`, which has unique derivatives.
  - All PDE `deriv` evaluations occur at interior points of $C^2$ domains (`0 < x ∧ 0 < t` or `0 < t`), and all restricted neighborhood filters in `Tendsto` conclusions are nontrivial.
- **Fidelity differences from Evans (2010), §2.4.1 (p. 69) and §2.4.2 (p. 81):**
  - `waveHalfLine` uses `if t ≤ x` so it is total on $\mathbb{R} \times \mathbb{R}$ and agrees with Evans formula (10) on $x > t > 0$ and $0 < x < t$.
  - `waveHalfLine_contDiffOn`–`waveHalfLine_tendsto_deriv` explicitly include Evans's p. 69 compatibility condition $g''(0^+) = 0$.
  - `waveDuhamel_*` formalize the $n = 1$ specialization of Theorem 4 / Example (i) (p. 81) under $f \in C^1(\mathbb{R} \times [0, \infty))$.
- **Uncertainties:** None.
