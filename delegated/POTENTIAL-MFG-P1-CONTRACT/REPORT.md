# Report — `POTENTIAL-MFG-P1-CONTRACT`

## Summary

All 8 proposed headline theorems in `lean/MFG/Potential/Defect.lean` and `lean/MFG/Potential/ClassicalOptimality.lean` are proved and now have vault notes in `vault/MFG/Potential/`. However, **no challenge files were created** because every single one of the 8 theorem signatures depends on at least one definition or abbreviation declared outside `Spec/` and `Interface/` (in `Defect.lean` or `ClassicalOptimality.lean`), and `CheckChallenge.lean` requires syntactic equality (`Expr.equal`) of elaborated types while forbidding challenges from importing solution modules or copying definitions.

## Notes written

All 8 notes in `allowed_paths` were written in `vault/MFG/Potential/` without a `challenge` or `task` field:

1. `vault/MFG/Potential/Coupling-Fenchel-Defect-and-Vacuum-Complementarity.md` — `MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff`
2. `vault/MFG/Potential/Clipped-Hamilton-Jacobi-Source-Preserves-Half-Line-Conjugate.md` — `MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling`
3. `vault/MFG/Potential/Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity.md` — `MFG.Potential.hamiltonian_flux_defect_nonneg`
4. `vault/MFG/Potential/Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization.md` — `MFG.Potential.hamiltonian_flux_defect_eq_zero_iff`
5. `vault/MFG/Potential/Classical-Cylinder-Potential-MFG-Weak-Duality.md` — `MFG.Potential.cylinder_primal_dual_weak_duality_c1`
6. `vault/MFG/Potential/Classical-Potential-MFG-Solution-Minimizes-Primal-and-Dual-Functionals.md` — `MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual`
7. `vault/MFG/Potential/Smooth-Primal-Potential-MFG-Minimizer-Euler-Lagrange-Complementarity.md` — `MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange`
8. `vault/MFG/Potential/Stationary-Torus-Potential-MFG-Saddle-Point-Optimality.md` — `MFG.Potential.torus_stationary_potential_mfg_saddle_point`

No proposed note name in `allowed_paths` was left unmatched.

## Challenges left out and blocking definitions

Neither `Challenges/MFG/Potential/Defect.{lean,json}` nor `Challenges/MFG/Potential/ClassicalOptimality.{lean,json}` was created (avoiding empty challenge files). Every headline theorem in both modules is blocked from entering a challenge by definitions living outside `Spec/` and `Interface/`:

- **`lean/MFG/Potential/Defect.lean`:**
  - `MFG.Potential.halfLineExtend` (`noncomputable abbrev`, line 67) — blocks `coupling_fenchel_defect_nonneg_and_eq_zero_iff`, `clipped_source_preserves_conjugate_and_identifies_coupling`, and all 4 theorems in `ClassicalOptimality.lean`.
  - `MFG.Potential.perspective` (`noncomputable def`, line 57) — blocks `hamiltonian_flux_defect_nonneg`, `hamiltonian_flux_defect_eq_zero_iff`, `cylinder_primal_dual_weak_duality_c1`, `cylinder_classical_solution_minimizes_primal_and_dual`, and `torus_stationary_potential_mfg_saddle_point`.
  - `MFG.Potential.hamiltonianLagrangian` (`noncomputable abbrev`, line 72) — blocks the same 5 theorems as `perspective`.
- **`lean/MFG/Potential/ClassicalOptimality.lean`:**
  - `MFG.Potential.c1SpaceGrad` (`noncomputable abbrev`, line 53) — blocks `cylinder_primal_dual_weak_duality_c1`, `cylinder_classical_solution_minimizes_primal_and_dual`, and `cylinder_smooth_primal_minimizer_euler_lagrange`.
  - `MFG.Potential.smoothTorusGrad` (`noncomputable abbrev`, line 58) — blocks `torus_stationary_potential_mfg_saddle_point`.
  - `MFG.Potential.smoothTorusLaplacian` (`noncomputable abbrev`, line 63) — blocks `torus_stationary_potential_mfg_saddle_point`.

Because `CheckChallenge.lean` checks `(withoutNames a.type).equal (withoutNames b.type)` (syntactic AST equality, not definitional equality), even `abbrev` constants appearing in a theorem's elaborated type cannot be unfolded in the challenge file. To unblock challenges, these 6 definitions must be moved into `Spec/` modules (e.g., `MFG.Spec.Potential.Basic`, or `AnalysisBase.Spec.Convex.Basic` for `perspective` once unified with Group G5, and `AnalysisBase.Spec.Sobolev.Cylinder` / `AnalysisBase.Spec.Domains.Torus` for the gradient/Laplacian abbreviations).

## Unmatched declarations without note names in `allowed_paths`

### Definitions (need definition notes once moved to `Spec/`):
- `MFG.Potential.perspective` (`lean/MFG/Potential/Defect.lean:57`) — suggested note name: `Density-Flux-Perspective-Functional` (or unified with `AnalysisBase.Convex.perspective` if moved to `AnalysisBase/Spec/Convex/`).
- `MFG.Potential.halfLineExtend` (`lean/MFG/Potential/Defect.lean:67`) — suggested note name: `Half-Line-Extension` (or bundled into a `Potential-MFG-Notation` / `Coupling-Half-Line-Extension` definition note).
- `MFG.Potential.hamiltonianLagrangian` (`lean/MFG/Potential/Defect.lean:72`) — suggested note name: `Hamiltonian-Lagrangian` (or bundled with `Density-Flux-Perspective-Functional`).
- `MFG.Potential.c1SpaceGrad` (`lean/MFG/Potential/ClassicalOptimality.lean:53`) — suggested note name: bundle into `Cylinder-Test-Function` if moved to `AnalysisBase.Spec.Sobolev.Cylinder`.
- `MFG.Potential.smoothTorusGrad` and `MFG.Potential.smoothTorusLaplacian` (`lean/MFG/Potential/ClassicalOptimality.lean:58,63`) — suggested note name: bundle into `Smooth-Periodic-Function` if moved to `AnalysisBase.Spec.Domains.Torus`.

### Non-private helper theorems (internal helpers, not in proposal):
`lean/MFG/Potential/Defect.lean` also exposes 4 non-private helper theorems not listed in `docs/proposals/POTENTIAL-MFG-P1.md`:
- `MFG.Potential.halfLine_strictConvex` (line 80)
- `MFG.Potential.halfLine_support` (line 101)
- `MFG.Potential.halfLine_coercive_optimizer` (line 145)
- `MFG.Potential.measurable_conjugate_halfLineExtend` (line 268)

These appear to be internal supporting lemmas rather than headline results, so no notes are needed for them unless they are later promoted to public targets.

## Checks run

- **Lean builds:** None run, because no challenge modules were created (per task instructions, no `lake build`, `mfg.py check`, or `mfg.py refresh` was run).
- **Python validation:** Ran read-only validation using `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`) across all 8 new notes:
  - All 8 notes parsed cleanly with `load_notes`.
  - `check_statement` returned `[]` (0 problems) on all 8 notes.
  - `book.fragment` rendered cleanly on all 8 notes.
  - All bibliography keys (`gomesTimeDependentFirstOrder2024`, `Ekeland`, `GPV`) resolved in `bibliography/`.
  - All wiki-links (`[[Fenchel-Conjugate]]`, `[[Cylinder-Measure]]`, `[[Cylinder-Test-Function]]`, `[[Torus-Measure]]`, `[[Smooth-Periodic-Function]]`) resolved to existing vault notes.

## Vacuity, fidelity, and observations

None of the 8 theorems is vacuous or false; all 8 have explicit non-empty model witnesses (e.g., quadratic $f(s) = s$, $F(s) = s^2/2$, $H(p) = \lVert p \rVert^2/2$). Key checks and minor observations:

- **`.toReal` safety:** Every occurrence of `.toReal` on `conjugate (halfLineExtend ...)` or `perspective (hamiltonianLagrangian ...)` is guarded by explicit `< ⊤` finiteness hypotheses (or proved finite in the optimal-flux case) and bounded below by a finite real value from `0 ≤ m`, so `.toReal` is never evaluated at `⊤` or `⊥`.
- **Integrability:** All Bochner integrals in `ClassicalOptimality.lean` are guarded by explicit `Integrable` hypotheses (including `hm0_int` in `cylinder_primal_dual_weak_duality_c1`, retained via `let _ := hm0_int` specifically so `∫ m0 * v(0, ·)` is genuine). In `cylinder_smooth_primal_minimizer_euler_lagrange`, coercivity, lower boundedness, `F z 0 = 0`, Carathéodory measurability, and local boundedness of `H` and `dH` ensure the primal functional integrals in `hu_min` are genuine finite Bochner integrals.
- **Unrestricted `T : ℝ` in P2.1 and P2.2:** Neither `cylinder_primal_dual_weak_duality_c1` nor `cylinder_classical_solution_minimizes_primal_and_dual` assumes `0 < T`. For `T ≤ 0`, `cylinderMeasure d T = 0` and both theorems degenerate to the torus terminal-initial comparison; this is mathematically valid and noted in `## Fidelity`.
- **Unused hypotheses in P2.3 proof:** `cylinder_smooth_primal_minimizer_euler_lagrange` takes `hT : 0 < T` and `hH_conv : ∀ z, ConvexOn ℝ univ (H z)`, which are not used in the proof body (bound via `have _ := ⟨hT, hH_conv⟩` at line 505). Both are natural physical/mathematical assumptions and do not cause vacuity; noted in `## Fidelity`.
- **Vacuum repair in P2.3:** Correctly repairs Gomes & Ricciardi Proposition 3.1 (p. 9) on the vacuum region `{m = 0}` by concluding complementarity `≤ f z (m z)` (with equality on `{m > 0}`) rather than unconditional equality.
- **Arbitrary `ν : ℝ` in P2.4:** `torus_stationary_potential_mfg_saddle_point` requires no sign restriction on `ν` because `ν * m * Δv` cancels identically upon integration.

## Open questions / uncertainties

- Where the 6 blocking definitions should live in `Spec/`: `MFG.Potential.perspective` has a docstring noting it is intended to unify with `AnalysisBase.Convex.perspective` once Group G5 lands; `c1SpaceGrad`, `smoothTorusGrad`, and `smoothTorusLaplacian` naturally belong in `AnalysisBase/Spec/Sobolev/Cylinder.lean` and `AnalysisBase/Spec/Domains/Torus.lean` (or a new `MFG/Spec/Potential/Basic.lean` alongside `halfLineExtend` and `hamiltonianLagrangian`).
