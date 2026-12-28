# Report: VISCOSITY-CONSISTENCY-CONTRACT

## Notes and challenges written

### Vault notes (`vault/PDEBase/HamiltonJacobi/`)
- `Viscosity-Subsolution.md` (`definition`, `PDEBase.HamiltonJacobi.IsViscositySubsolution`, no `challenge`)
- `Viscosity-Supersolution.md` (`definition`, `PDEBase.HamiltonJacobi.IsViscositySupersolution`, no `challenge`)
- `Viscosity-Solution.md` (`definition`, `PDEBase.HamiltonJacobi.IsViscositySolution`, no `challenge`)
- `Classical-Solution-Is-Viscosity-Solution.md` (`theorem`, `isViscositySubsolution_of_classical`, `isViscositySupersolution_of_classical`, `isViscositySolution_of_classical`, no `challenge`)
- `Viscosity-Smooth-Test-Equivalence.md` (`theorem`, `isViscositySubsolution_iff_contDiffOn_infty`, `isViscositySupersolution_iff_contDiffOn_infty`, `isViscositySolution_iff_contDiffOn_infty`, no `challenge`)
- `Touching-By-C1-Function.md` (`theorem`, `exists_contDiff_one_touching_above`, `exists_contDiff_one_touching_below`, `challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityBasics"`)
- `Viscosity-Solution-Consistency.md` (`theorem`, `viscositySubsolution_pde_le_zero_of_differentiableAt`, `viscositySupersolution_pde_ge_zero_of_differentiableAt`, `viscositySolution_pde_eq_zero_of_differentiableAt`, `pde_eq_zero_of_contDiffOn_infty_viscosity`, no `challenge`)

### Challenge files (`Challenges/PDEBase/HamiltonJacobi/`)
- `Challenges/PDEBase/HamiltonJacobi/ViscosityBasics.lean` (exact signatures of the three theorems whose signatures use only Mathlib definitions: `exists_contDiff_one_touching_above`, `exists_contDiff_one_touching_below`, and `pde_eq_zero_of_contDiffOn_infty_viscosity`, with `sorry` proofs)
- `Challenges/PDEBase/HamiltonJacobi/ViscosityBasics.json` (listing those three targets under `theorem_names` and `PDEBase.HamiltonJacobi.ViscosityBasics` as `solution_module`)

## Definitions blocking challenges and results left out of the challenge

The three public definitions in `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean` live outside `Spec/` and `Interface/`:
1. `PDEBase.HamiltonJacobi.IsViscositySubsolution`
2. `PDEBase.HamiltonJacobi.IsViscositySupersolution`
3. `PDEBase.HamiltonJacobi.IsViscositySolution`

Because of these three definitions, the following nine proved theorems could not be included in `Challenges/PDEBase/HamiltonJacobi/ViscosityBasics.lean`:
- `isViscositySubsolution_of_classical`, `isViscositySupersolution_of_classical`, `isViscositySolution_of_classical`
- `isViscositySubsolution_iff_contDiffOn_infty`, `isViscositySupersolution_iff_contDiffOn_infty`, `isViscositySolution_iff_contDiffOn_infty`
- `viscositySubsolution_pde_le_zero_of_differentiableAt`, `viscositySupersolution_pde_ge_zero_of_differentiableAt`, `viscositySolution_pde_eq_zero_of_differentiableAt`

Consequently, `Classical-Solution-Is-Viscosity-Solution.md`, `Viscosity-Smooth-Test-Equivalence.md`, and `Viscosity-Solution-Consistency.md` have no `challenge` field (even though `pde_eq_zero_of_contDiffOn_infty_viscosity`, one of the four declarations in `Viscosity-Solution-Consistency.md`, is included in the challenge; putting `challenge` on `Viscosity-Solution-Consistency.md` would fail coherence on its other three blocked declarations). Moving those three definitions into `Spec/` will allow all twelve theorems to enter the challenge.

## Results left out from notes / unlisted headline results

- **Results left out from notes:** None. All seven proposed notes correspond to proved declarations/definitions in `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean`.
- **Unlisted headline results:** None. The module declares no other public theorems or definitions.

## Build verification

- Built `Challenges.PDEBase.HamiltonJacobi.ViscosityBasics` via `lake build Challenges.PDEBase.HamiltonJacobi.ViscosityBasics`: succeeded with only the expected `sorry` warnings on the three challenge targets (and the standard Mathlib module-system notice).
- Verified character-for-character equality between the three theorem signatures in `Challenges/PDEBase/HamiltonJacobi/ViscosityBasics.lean` and `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean`.

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the definitions or theorems are vacuous:
  - Hypotheses are satisfiable (e.g., $I = (0, 1)$, $H \equiv 0$, $u \equiv 0$).
  - Test functions are globally `ContDiff ℝ 1` (or `ContDiffOn ℝ ∞` on the open set `I ×ˢ Set.univ`), so `fderiv ℝ φ (t₀, x₀)` is always a genuine classical Fréchet derivative.
  - Classical derivatives of `u` appear only under `DifferentiableAt ℝ u (t, x)`, ensuring `deriv (fun s => u (s, x)) t` and `fderiv ℝ (fun y => u (t, y)) x` are genuine classical partial derivatives.
  - No integrals or divisions appear in any signature.
- **Fidelity differences from Evans (2010), §10.1 (pp. 579–586):**
  - Lean uses a general time set `I : Set ℝ` and time-dependent Hamiltonian `H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ` rather than autonomous $H(Du, x)$ on $(0, \infty)$.
  - `IsViscositySolution` captures only the interior PDE conditions (16)–(17) against globally $C^1$ test functions, separating continuity and initial data into theorem hypotheses; equivalence with $C^\infty(I \times \mathbb{R}^d)$ test functions is proved explicitly in `Viscosity-Smooth-Test-Equivalence.md`.
- **Uncertainties:** None.
