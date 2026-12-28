# Report: `TRAN-RADIAL-WELLS`

Branch: `work/TRAN-RADIAL-WELLS`

## Targets proved

All five challenge targets were proved in their exact challenge signatures, with zero `sorry`s and zero extra axioms:

1. `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianTwoWells.lean` (Challenge: `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianTwoWells.lean`, Lemma 4.34 / `TRAN-LEM-4-34`):
   - `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_min_of_radial_twoWells`
   - `PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_radial_twoWells`
2. `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianRadialWells.lean` (Challenge: `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianRadialWells.lean`, Theorem 4.35 and Remark 4.36 (ii) / `TRAN-THM-4-35`):
   - `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_radialWells`
   - `PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_radialWells`
   - `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_radialWells_large_oscillation`

Zero targets were left unproved.

## Library and Mathlib reuse

- `PDEBase.HamiltonJacobi.EffectiveHamiltonianComparison`:
  `isCellConstant_neg_iff`, `existsUnique_isCellConstant_of_antiCoercive`,
  `exists_lipschitz_cell_solution_of_antiCoercive`, `isCellConstant_add_const_iff`,
  `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_add_const`,
  `isCellConstant_le_effectiveHamiltonian`, `effectiveHamiltonian_mono`,
  `abs_isCellConstant_sub_le_of_antiCoercive`, `continuous_le_effectiveHamiltonian`,
  `IsPeriodicCoerciveHamiltonian.eq_of_mem_frechetSubdiff_of_quasiconvex`,
  `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg_of_quasiconvex`,
  `isCellConstant_neg_of_quasiconcave_even`,
  `IsPeriodicCoerciveHamiltonian.quasiconvexOn_effectiveHamiltonian`,
  `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds`,
  `IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian`.
- `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell`:
  `effectiveHamiltonian_eq_max_of_radial_oneWell`,
  `effectiveHamiltonian_eq_max_of_radial_truncated`, plus `IsPeriodicCoerciveHamiltonian` and
  `QuasiconvexOn`/`ContinuousOn` patterns.
- `AnalysisBase.Convex.SupergradientLipschitz`:
  `lipschitzWith_of_forall_isSupergradient_norm_le` (Lemma 1.33, used in `RadialWellsInduction.lean`
  to pass from the subsolution supergradient norm bound on `D⁺w` to `‖p + q‖ ≤ s (2 * m - 1)` on
  `D⁻w`).
- `AnalysisBase.Convex.FrechetDifferentials`:
  `frechetSubdiff_neg_iff`, `mem_frechetSuperdiff`, `mem_frechetSubdiff`, `IsSubgradient`,
  `IsSupergradient`.
- `AnalysisBase.Domains.Torus`:
  `isBounded_range_of_periodic`, `IsPeriodic`.

## Restated private helpers (upstream candidates)

The following private helpers in `EffectiveHamiltonianComparison.lean` and
`EffectiveHamiltonianOneWell.lean` were restated (not edited in place, per packet scope) in
`lean/PDEBase/HamiltonJacobi/RadialWellsBranches.lean` and
`lean/PDEBase/HamiltonJacobi/RadialWellsQuasiconcave.lean`:

- From `EffectiveHamiltonianComparison.lean`:
  - `exists_isMax_isMin_of_periodic_radial` (periodic continuous functions attain global extrema).
  - `quasiconvexOn_sub_const_radial` (subtracting a constant preserves `QuasiconvexOn`).
- From `EffectiveHamiltonianOneWell.lean`:
  - `continuous_radial_of_continuousOn`
  - `isPeriodicCoerciveHamiltonian_scale_sub_radial`
  - `isPeriodicCoerciveHamiltonian_reflect_anti_radial`
  - `quasiconvexOn_reflect_add_radial`
  - `quasiconvexOn_max_const_radial`
  - `eq_of_rough_const_radial`
  - `continuousOn_Icc_of_lip_radial`
  - Step 2 argument of Theorem 4.28: `radial_step2_quasiconvex` (in `RadialWellsQuasiconcave.lean`).
  - Step 4 deformation loop: `effectiveHamiltonian_eq_max_of_radial_split` (in
    `RadialWellsDeformation.lean`, refactored cleanly for a general splitting `H = max H₁ K`).

All of the above are good upstream candidates to make public in their source modules.

## New definitions and helper declarations

No new public or private `def`, `structure`, `class`, or `inductive` was introduced in any file
(only the `private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)` shorthand).

Helper modules created (all lemmas/theorems only):

- `lean/PDEBase/HamiltonJacobi/RadialWellsBranches.lean`:
  - General radial/periodic helpers: `exists_isMax_isMin_of_periodic_radial`,
    `continuous_radial_of_continuousOn`, `tendsto_radial_atTop`, `tendsto_radial_atBot`,
    `isPeriodicCoerciveHamiltonian_of_radial`, `isPeriodicCoerciveHamiltonian_scale_sub_radial`,
    `isPeriodicCoerciveHamiltonian_reflect_anti_radial`, `quasiconvexOn_radial_of_monoOn`,
    `quasiconcaveOn_radial_of_antiOn`, `quasiconvexOn_sub_const_radial`,
    `quasiconvexOn_reflect_add_radial`, `quasiconvexOn_max_const_radial`,
    `strictMonoOn_glue_Icc_Ici`, `strictAntiOn_glue_Icc_Icc`, `strictAntiOn_glue_Icc_Ici`,
    `eq_of_rough_const_radial`, `continuousOn_Icc_of_lip_radial`.
  - `IsRadialWellProfile` lemmas: `s_strictMono`, `s_nonneg`, `s_pos`, `min_strictAnti`,
    `max_strictMono`, `le_on_Icc_even`, `le_last`, `le_prev_max`.
  - `IsRadialWellBranches` lemmas: `last_le_phi`, `k_eq_phi_on_Icc`, `k_eq_odd_on_Ici`,
    `phi_eq_max_last_k`, `hm1_eq_phi_on_Icc`, `hm1_eq_even_on_Ici`, `k_eq_min_hm1_odd`,
    `k_pred_le_k`, `isRadialWellProfile_pred`, `isRadialWellBranches_pred`.
- `lean/PDEBase/HamiltonJacobi/RadialWellsQuasiconcave.lean`:
  - `radial_step2_quasiconvex`, `radial_step3_quasiconcave`,
    `effectiveHamiltonian_eq_max_of_trunc_increasing`.
- `lean/PDEBase/HamiltonJacobi/RadialWellsReflection.lean`:
  - `isCellConstant_reflect_shift_iff`, `isCellConstant_eq_min_of_trunc_decreasing`,
    `twoWells_K_formulas`.
- `lean/PDEBase/HamiltonJacobi/RadialWellsDeformation.lean`:
  - `effectiveHamiltonian_eq_max_of_radial_split`.
- `lean/PDEBase/HamiltonJacobi/RadialWellsInduction.lean`:
  - `radialWells_k_formula`, `radialWells_H_formula`, `radialWells_even_aux`.
- `lean/PDEBase/HamiltonJacobi/RadialWellsLargeOscillation.lean`:
  - `effectiveHamiltonian_eq_max_of_radialWells_large_oscillation_aux`.

## Deviations from the book's text and induction-step analysis

1. **Theorem 4.35 (`k_{m-1}` reflection and why `-k_{m-1}(-q)` is not one-well for `m ≥ 2`)**:
   - The book suggests obtaining `k_{m-1} = min (min (H̄ₘ₋₁ p) c) (φ (s (2 * m - 1)) - max V)` by
     reflecting `-k_{m-1}(-q)` and "basically repeating" the one-well / two-well proof.
   - For `m ≥ 2`, `ψ r := φ (s (2 * m - 1)) - min (φ r) (φs (2 * m - 1) r)` is **not** a
     one-well radial profile: its inner branch `ψ₁ r = φ (s (2 * m - 1)) - φ_{m-1} r` has
     `m - 1 ≥ 1` wells on `[0, s (2 * m - 1)]`, so it is neither strictly increasing nor
     quasiconcave there, and no quasiconcave majorant `H̃₂ ≥ ψ` can match `c_K` at small `|p|` when
     `H̄ₘ₋₁` lies in the inner wells (`H̄ₘ₋₁ = k_{m-2}`).
   - **No extra hypothesis is needed in Theorem 4.35**: in `radialWells_k_formula`, Step 1, Step 2
     (from the strictly increasing outer branch `ψ₂`), and Step 4 (`effectiveHamiltonian_eq_max_of_radial_split`)
     require no quasiconcavity of `ψ₁`, and Step 3 at any `σ ∈ [0, 1]` with `c_K ≥ 0` closes
     directly without case-splitting on `H̄ₘ₋₁`:
     any continuous periodic cell solution `w` of `φ_{m-1}(p + Dw) + σ W = φ(s(2m-1)) - c_K`
     satisfies `φ_{m-1}(ξ) ≤ φ(s(2m-1))` for all `ξ - p ∈ D⁺w(x)` (since `σ W ≥ 0` and
     `c_K ≥ 0`), which forces `‖ξ‖ ≤ s(2m-1)` via strict monotonicity of `φs(2m-2)` (as
     `φ_{m-1} ≥ φs(2m-2)`). By
     `lipschitzWith_of_forall_isSupergradient_norm_le`, `x ↦ ⟪p, x⟫ + w x` is
     `s(2m-1)`-Lipschitz, forcing `‖p - q‖ ≤ s(2m-1)` on all `-q ∈ D⁻w(y)`. On `[0, s(2m-1)]`,
     `φ_{m-1} = φ = k_{m-1}`, so `v = -w` is a continuous periodic subsolution of
     `ψ(-p + Dv) - σ W ≤ c_K`, giving `H̄_ψ(-p) ≤ c_K` immediately.
   - Only the evenness proof (`radialWells_even_aux`) actually requires induction on `m` (stepping
     from `m - 1` to `m` via `isRadialWellProfile_pred` and `isRadialWellBranches_pred`).

2. **Theorem 4.35 (`H̄ₘ` formula, `radialWells_H_formula`)**:
   - Uses `effectiveHamiltonian_eq_max_of_radial_split` shifted by `φ (s (2 * m))` and `V - V y₀`,
     with quasiconcave majorant `min (φs (2 * m - 1) ‖q‖) (φ (s (2 * m - 1))) - φ (s (2 * m))`.
     Its cell constant is computed via `isCellConstant_eq_min_of_trunc_decreasing`, and Step 3
     compares against `radialWells_k_formula` on the scaled potential `σ (V - V y₀)` using
     `effectiveHamiltonian_mono` when `H̄ₘ₋₁` attains the minimum.

3. **Remark 4.36 (ii) (`RadialWellsLargeOscillation.lean`)**:
   - Derived directly from Theorem 4.35's formulas (`radialWells_H_formula` and
     `radialWells_k_formula`) per `TASK.md`, rather than via Corollary 4.33.

4. **Upstream assumption from `TRAN-NONCONVEX-ONE-WELL` (`paper_registry/misprints/Tran2021.md` row 35)**:
   - Uses the off-closure inequality `H₁ < 0` on `{‖q‖ < R}` (and similarly `H₂ < 0` off the closure
     in the one-well theorems called by `RadialWellsReflection.lean`). No new misprints were found.

## Verification

All checks ran after the final edits (`mfg.py fix` + rebuild):

- `python3 tools/mfg.py with-slot -- lake build PDEBase.HamiltonJacobi.EffectiveHamiltonianRadialWells PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells check_axioms`:
  exited `0` (`Build completed successfully (9114 jobs)`), with zero warnings on our files.
- `lake exe check_axioms` on all 8 modules (via `python3 tools/mfg.py with-slot`):
  - `PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells`: `check_axioms: OK (1001 declarations)`
  - `PDEBase.HamiltonJacobi.EffectiveHamiltonianRadialWells`: `check_axioms: OK (1036 declarations)`
  - `PDEBase.HamiltonJacobi.RadialWellsBranches`: `check_axioms: OK (946 declarations)`
  - `PDEBase.HamiltonJacobi.RadialWellsQuasiconcave`: `check_axioms: OK (953 declarations)`
  - `PDEBase.HamiltonJacobi.RadialWellsReflection`: `check_axioms: OK (994 declarations)`
  - `PDEBase.HamiltonJacobi.RadialWellsDeformation`: `check_axioms: OK (955 declarations)`
  - `PDEBase.HamiltonJacobi.RadialWellsInduction`: `check_axioms: OK (1026 declarations)`
  - `PDEBase.HamiltonJacobi.RadialWellsLargeOscillation`: `check_axioms: OK (1032 declarations)`
- `python3 tools/mfg.py preflight`:
  exited `0` (`Pre-flight: no problems found.`).
