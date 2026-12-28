# Report: TRAN-VISCOSITY-STABILITY

## Summary

Formalized Theorem 1.17 (`Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789; proof lines
791–807) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, for the library's
viscosity solution predicates (`IsViscositySubsolution`, `IsViscositySupersolution`,
`IsViscositySolution` in `PDEBase.Spec.HamiltonJacobi.Viscosity`), in
`lean/PDEBase/HamiltonJacobi/ViscosityStability.lean`.

## Results stated and proved

All in `lean/PDEBase/HamiltonJacobi/ViscosityStability.lean`, matching the exact signatures in
`docs/proposals/TRAN-VISCOSITY-STABILITY.md`:

1. `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime`:
   open-set space-time form of Tran Lemma 1.12 on `I ×ˢ Set.univ ⊆ ℝ × EuclideanSpace ℝ (Fin d)`
   with `I` open and `TendstoLocallyUniformlyOn`.
2. `PDEBase.HamiltonJacobi.isViscositySubsolution_of_tendstoLocallyUniformly`:
   Tran Theorem 1.17 for viscosity subsolutions.
3. `PDEBase.HamiltonJacobi.isViscositySupersolution_of_tendstoLocallyUniformly`:
   Tran Theorem 1.17 for viscosity supersolutions.
4. `PDEBase.HamiltonJacobi.isViscositySolution_of_tendstoLocallyUniformly`:
   Tran Theorem 1.17 for viscosity solutions.

## Relation to `StrictExtremaStability.lean` and library/Mathlib search

- Checked `lean/PDEBase/HamiltonJacobi/StrictExtremaStability.lean` (present in the clone): it
  proves Lemma 1.12 on `EuclideanSpace ℝ (Fin n)` with global `Continuous` and global
  `TendstoLocallyUniformly`. Because space-time here is `ℝ × EuclideanSpace ℝ (Fin d)` and
  `u_k → u` locally uniformly on the open set `I ×ˢ Set.univ`, we proved the required open-set
  space-time form `exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime` in
  `ViscosityStability.lean` (as instructed in `TASK.md`).
- Checked `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean` and
  `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean`: no stability theorem for viscosity solutions
  under locally uniform convergence existed in `lean/` or Mathlib.

## Proof fidelity and deviations

- Subsolution stability follows Tran's proof step by step:
  1. Replace the `C¹` test function `φ` by `ψ(t, x) = φ(t, x) + (t - t₀)² + ‖x - x₀‖²` so that
     `u - ψ` has a strict local maximum at `(t₀, x₀)` while `Dψ(t₀, x₀) = Dφ(t₀, x₀)`.
  2. Apply Lemma 1.12 (open-set space-time form) to obtain a subsequence `σ` and local maxima
     `z m ∈ I ×ˢ Set.univ` of `u_{σ m} - ψ` with `z m → (t₀, x₀)`.
  3. Apply the viscosity subsolution inequality for `u_{σ m}` at `z m`.
  4. Pass to the limit `m → ∞` using continuity of `Dψ`, locally uniform convergence `H_k → H`,
     and continuity of `H`.
- Supersolution stability is reduced to the subsolution theorem by negation
  (`u ↦ -u`, `H(t, x, p) ↦ -H(t, x, -p)`), matching Tran's remark that the supersolution case is
  analogous and the library's negation duality in `ViscosityBasics.lean`.
- Initial conditions and global regularity classes are kept outside the library's viscosity
  solution predicates, so they do not appear in the statements (as requested in `TASK.md`).

## New definitions

None.

## Source misprints

None observed in `chapter1-HJ.tex`, lines 772–807.

## Files written

- `lean/PDEBase/HamiltonJacobi/ViscosityStability.lean`
- `docs/proposals/TRAN-VISCOSITY-STABILITY.md`
- `delegated/TRAN-VISCOSITY-STABILITY/REPORT.md`

## Verification

- `lake build PDEBase.HamiltonJacobi.ViscosityStability check_axioms` (via `mfg.py with-slot`):
  succeeded with no warnings (aside from the repository-wide `import Mathlib` module-system notice)
  and no `sorry`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.ViscosityStability`:
  `check_axioms: OK (12 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (17060 declarations in 726 modules)`,
  `check_axioms: OK (13459 declarations)`, `coherence: 986 notes, 0 problems`; pre-existing
  non-fatal `status_edition` LaTeX warning on an unrelated file).
