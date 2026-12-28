# Report: `TRAN-NONCONVEX-ONE-WELL`

## Stated and Proved Results

All 24 public theorems across the three deliverable modules compile without `sorry` or custom axioms, with zero new public `def`, `structure`, or `abbrev` declarations (all helper definitions and lemmas are `private`), and `EffectiveHamiltonianFlatParts.lean` is neither created nor imported:

| Module | Lines | Public Theorems | Book Sources Covered |
|---|---:|---:|---|
| `lean/PDEBase/HamiltonJacobi/QuasiconvexSolutions.lean` | 468 | 2 | `chapter2-HJ.tex`, Exercise `exe: BJ for quasiconvex H` (lines 1354–1357) extending Theorems 2.32 & 2.34 (lines 1158–1272) |
| `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianComparison.lean` | 829 | 16 | `chapter2-HJ.tex` line 1243–1244 (`v ↦ -v`), `chapter-periodic.tex` §4.4 Corollary 4.19 (`cor: H bar even quasiconvex`, lines 1186–1190) & Exercise (lines 1161–1165), plus comparison/perturbation/rough-bound lemmas for §4.6 |
| `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneWell.lean` | 998 | 6 | `chapter-periodic.tex` §4.6 Theorem 4.28 (`thm:rep1`, lines 1493–1506), Corollary 4.30 (`cor:rep1`, lines 1674–1687), Corollary 4.32 (`cor:rep2`, lines 1701–1719), Corollary 4.33 (`cor:rep3`, lines 1750–1762) |

Exact vault proposals and character-for-character Lean signatures are recorded in `docs/proposals/TRAN-NONCONVEX-ONE-WELL.md` (all 24 signatures verified verbatim against the `.lean` files).

### Module Summary

1. **`PDEBase.HamiltonJacobi.QuasiconvexSolutions`** (`468` lines):
   - `isStaticViscositySubsolution_iff_ae_of_quasiconvex` (general `lam : ℝ`)
   - `isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_quasiconvex` (general `lam : ℝ`)
2. **`PDEBase.HamiltonJacobi.EffectiveHamiltonianComparison`** (`829` lines):
   - `isCellConstant_neg_iff`, `existsUnique_isCellConstant_of_antiCoercive`, `exists_lipschitz_cell_solution_of_antiCoercive`
   - `isCellConstant_rough_bounds`, `isCellConstant_add_const_iff`, `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_add_const`
   - `isCellConstant_le_effectiveHamiltonian`, `effectiveHamiltonian_mono`, `isCellConstant_le_of_antiCoercive`
   - `abs_effectiveHamiltonian_sub_le`, `abs_isCellConstant_sub_le_of_antiCoercive`, `continuous_le_effectiveHamiltonian`
   - `IsPeriodicCoerciveHamiltonian.eq_of_mem_frechetSubdiff_of_quasiconvex`, `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg_of_quasiconvex`, `isCellConstant_neg_of_quasiconcave_even`, `IsPeriodicCoerciveHamiltonian.quasiconvexOn_effectiveHamiltonian`
3. **`PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell`** (`998` lines):
   - `effectiveHamiltonian_eq_max_of_oneWell` (Theorem 4.28 representation)
   - `effectiveHamiltonian_neg_of_oneWell` (Theorem 4.28 evenness)
   - `effectiveHamiltonian_eq_max_of_radial_oneWell` (Corollary 4.30, covering both `n = 0` and `n > 0`)
   - `effectiveHamiltonian_eq_max_of_large_oscillation` and `quasiconvexOn_effectiveHamiltonian_of_large_oscillation` (Corollary 4.33)
   - `effectiveHamiltonian_eq_max_of_radial_truncated` (Corollary 4.32)

## Search Findings and Reused Declarations

Using `python3 tools/mfg.py search`, existing Mathlib and project infrastructure were reused directly instead of reimplementing convex/viscosity/gauge machinery:
- **Mathlib quasiconvexity & gauge APIs (`Mathlib/Analysis/Convex/Quasiconvex.lean`, `Mathlib/Analysis/Convex/Gauge.lean`, `Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`):** `QuasiconvexOn`, `QuasiconcaveOn`, `quasiconvexOn_iff_le_max`, `quasiconcaveOn_iff_min_le`, `QuasiconvexOn.monotone_comp`, `QuasiconvexOn.convex`, `Convex.integral_mem`; `gauge`, `continuous_gauge`, `gauge_lt_one_iff_mem_interior`, `gauge_le_one_iff_mem_closure`, `gauge_eq_one_iff_mem_frontier`, `gauge_neg`, `gauge_add_le`, `gauge_smul_of_nonneg`, `le_gauge_of_subset_closedBall`; and `intervalIntegral.continuous_primitive`, `intervalIntegral.integral_comp_mul_left`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mono_on`.
- **Project library infrastructure:** `ConvexSolutions.lean`, `LipschitzMollification.lean` (`gradient_mollify_eq_integral_sub`, standard bump mollifier), `CellProblem.lean` (`IsCellConstant`, `IsCellSolution`, `frechetSuperdiffWithin_univ`, `frechetSubdiffWithin_univ`), `CellProblemExistence.lean` (`effectiveHamiltonian_eq_of_isCellConstant`, coercivity/Lipschitz bounds for cell solutions), `EffectiveHamiltonianFormulas.lean` (`IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian`), and `EffectiveHamiltonian.lean` (`effectiveHamiltonian_rough_bounds`).

## Design Routes and Wording Decisions

1. **General `lam : ℝ` in Item 1 (`QuasiconvexSolutions.lean`):** Matches `ConvexSubsolutions.lean` and `ConvexSolutions.lean` (stronger than Tran's `λ ≥ 0`), needed seamlessly for reflection `q ↦ λ u y + H y (-q)` with zero linear term.
2. **Packet route for evenness of `H̄₁` (`EffectiveHamiltonianComparison.lean`):** `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg_of_quasiconvex` uses the Item 1 subdifferential characterization (`eq_of_mem_frechetSubdiff_of_quasiconvex`), cell-problem reflection (`v ↦ -v`), and `isLeast_effectiveHamiltonian`, avoiding any dependency on the unformalized quasiconvex inf-max formula (`exe:inf-sup formula for quasiconvex H`).
3. **Separable continuous lower bound (`continuous_le_effectiveHamiltonian`):** Stated with arbitrary `Continuous f` and `∀ y q, f y ≤ H y q` to conclude `f y₀ ≤ effectiveHamiltonian hH p`, applied in `oneWell_step1`, Corollary 4.32, and Corollary 4.33 with `f y = -V y` or `-M + V₀ y`.
4. **Gauge-modulus majorant `H₂⁺` in Corollary 4.33 (`EffectiveHamiltonianOneWell.lean`):** Rather than assuming the unused `H₂` hypothesis, `exists_large_osc_majorant` constructs a continuous, even, quasiconcave majorant `H₂⁺(p) = φ(1 - gauge U p)` above `H` on `U` using the upper oscillation modulus `ω(s) = sSup (H '' {q ∈ closure U | 1 - gauge U q ≤ s})`, extended to `ℝ` and smoothed via `ω_hat(s) = ∫ t in 1..2, ω_ext(s * t)`, then applies Theorem 4.28 to `H⁺ = max H H₂⁺` after shifting `V` to `V₀ = V - V y₀`.

## Misprints and Omitted / Out-of-Scope Items

- **Misprint `TRAN-THM-4-28-CLOSURE` (`paper_registry/misprints/Tran2021.md`, row 35):** Condition `eq: H bar nonconvex simplest case 2` (`chapter-periodic.tex`, lines 1466–1473) prints `H₂ < 0` on `ℝⁿ \ U`, contradicting continuity of `H₂` and `H = 0` on `∂U`. Theorem 4.28 (`effectiveHamiltonian_eq_max_of_oneWell`), `effectiveHamiltonian_neg_of_oneWell`, Corollary 4.30 (`effectiveHamiltonian_eq_max_of_radial_oneWell`), and Corollary 4.32 (`effectiveHamiltonian_eq_max_of_radial_truncated`) use `hH₂_out : ∀ p ∉ closure U, H₂ p < 0`. Connectedness of `U` is not required by Step 4 and is omitted.
- **Misprints 11 & 12 (`paper_registry/misprints/Tran2021.md`, rows 11–12):** Corollary 4.32 (`effectiveHamiltonian_eq_max_of_radial_truncated`) uses the corrected truncated convex branch `max (ψ₁ ‖p‖) 0`.
- **Omitted / out-of-scope items:** Optional Item 7 (Lemma 4.34, `thm:rep2`, `EffectiveHamiltonianTwoWells.lean`) was omitted to prioritize stability and keep deliverables cleanly factored; Theorem 4.35 (`thm:rep2-p`, multi-well) is out of scope.

## Verification

- **Line counts (`wc -l`, all `< 1000`):**
  - `lean/PDEBase/HamiltonJacobi/QuasiconvexSolutions.lean`: `468` lines
  - `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianComparison.lean`: `829` lines
  - `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneWell.lean`: `998` lines
- **Pre-flight check:**
  `python3 tools/mfg.py preflight` → `Pre-flight: no problems found.` (exit `0`).
- **Build and axiom verification:**
  `python3 tools/mfg.py with-slot --purpose "build TRAN-NONCONVEX-ONE-WELL and check axioms" -- sh -c 'lake build PDEBase.HamiltonJacobi.QuasiconvexSolutions PDEBase.HamiltonJacobi.EffectiveHamiltonianComparison PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell check_axioms && lake exe check_axioms PDEBase.HamiltonJacobi.QuasiconvexSolutions PDEBase.HamiltonJacobi.EffectiveHamiltonianComparison PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell'`
  → `Build completed successfully (9091 jobs).`
  → `check_axioms: OK (683 declarations)` (exit `0`, zero `sorry`, zero custom axioms, zero tactic/linter warnings).
