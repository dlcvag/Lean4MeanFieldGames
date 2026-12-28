# SLICE-TRACE Report

- **Branch:** `work/SLICE-TRACE`
- **Agent:** `antigravity`
- **Status:** Complete (all 5 task items finished, compiled, and axiom-checked)

## Summary of Work

All five objectives of `delegated/SLICE-TRACE/TASK.md` are proved in Lean without `sorry` or non-standard axioms:

1. **Integral representative from the weak time equation (`lean/AnalysisBase/Sobolev/CylinderRepresentative.lean`)**
   - Defined `scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun`, and `canonicalRep` directly on `ℝ × UnitAddTorus (Fin d)`.
   - Proved `hasWeakTimeDeriv_scalarTerminalPrimitive` by Fubini and fibrewise integration by parts (`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`).
   - Proved `HasWeakTimeDeriv.ae_eq_timeMean_of_zero`: if `HasWeakTimeDeriv w 0` on `(0, T) × 𝕋^d` (`0 < T`), then `w` agrees a.e. with its spatial time mean `z ↦ timeMean T w z.2`, by testing against separated test functions whose temporal profile is the antiderivative of `η - T⁻¹ ∫_0^T η`.
   - Deduced `HasWeakTimeDeriv.ae_eq_canonicalRep`: any pair `(f, g)` satisfying `HasWeakTimeDeriv f g` (`0 < T`) satisfies `f =ᵐ[cylinderMeasure d T] canonicalRep T f g`, together with the boundary pairing identity `HasWeakTimeDeriv.integral_add_timeDeriv_eq_boundary`.
   - Proved spatial `L^p` slice and increment bounds (`eLpNorm_intervalSlice_le`, `memLp_intervalSlice`, `eLpNorm_one_intervalSlice_le`, `eLpNorm_canonicalRep_slice_le`, `memLp_canonicalRep_slice`) for all `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`) via time Hölder (`MemLp.integrable_mul` / `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`) and spatial Tonelli (`lintegral_prod_symm`).
   - Constructed `canonicalTimeRep : ℝ → SpatialLp d p` and proved `continuousOn_canonicalTimeRep` and `HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep` for all `1 ≤ p ≤ ∞`.

2. **Bounded slice trace on the weak graph (`lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`)**
   - Defined `sobolevTimeRep hT.le u : ℝ → SpatialLp d p` for `u : SobolevGraph d T p` and proved `isTimeRepresentative_sobolevTimeRep`, `continuousOn_sobolevTimeRep`, `sobolevTimeRep_unique`, algebraic linearity (`sobolevTimeRep_zero`, `sobolevTimeRep_add`, `sobolevTimeRep_smul`, `sobolevTimeRep_sub`), and the Sobolev graph norm bound `norm_sobolevTimeRep_le`.
   - Constructed the bounded linear slice trace operator `sliceTrace hT p hs : SobolevGraph d T p →L[ℝ] SpatialLp d p` (`terminalTrace` at `t = T` and `initialTrace` at `t = 0`), with operator norm bound `norm_sliceTrace_le`, Hölder time-increment bound `norm_sliceTrace_sub_le`, and classical test compatibility `sliceTrace_c1`.

3. **Terminal kernel characterization and closed affine subspace (`lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`)**
   - Proved `directionResidual_none_of_vanishesAt_zero` and `mem_terminalWeakGraph_iff_terminalTrace_eq_zero`: for `0 < T` and `u : SobolevGraph d T p`, `u.1 ∈ terminalWeakGraph d T p ↔ terminalTrace hT p u = 0`.
   - Proved `ker_terminalTrace`, defined `terminalDataSet hT p uT` and `terminalDataAffineSubspace hT p uT`, and proved `isClosed_terminalDataSet` and `isClosed_terminalDataAffineSubspace`.

4. **Transfer of Poincaré bounds and Green formulas to Sobolev classes (`lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`)**
   - Proved slice and cylinder `L^p` Poincaré bounds for `u.1 ∈ terminalWeakGraph d T p`: `norm_sliceTrace_le_of_mem_terminalWeakGraph`, `norm_sliceTrace_le_uniform_of_mem_terminalWeakGraph`, `ae_eq_scalarTerminalPrimitive_of_mem_terminalWeakGraph`, `eLpNorm_value_le_of_mem_terminalWeakGraph`, and `norm_value_le_of_mem_terminalWeakGraph` (`‖u.1 none‖ ≤ T * ‖u.1 (some none)‖`).
   - Proved `sobolev_time_green` for `u : SobolevGraph d T p` and `v : SobolevGraph d T q` with `[ENNReal.HolderTriple p q 1]`, its zero-terminal specializations `sobolev_time_green_of_mem_terminalWeakGraph_left` and `sobolev_time_green_of_mem_terminalWeakGraph_right`, and the spatial Green formula `sobolev_space_green_c1`.

5. **Weak derivative uniqueness and value-map injectivity (`lean/AnalysisBase/Sobolev/Cylinder.lean`)**
   - Constructed separated cylinder test functions `C1PeriodicTest.separated` with derivative and boundary lemmas.
   - Proved `ae_eq_zero_of_integral_smoothPeriodic`, `ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero`, `ae_eq_zero_of_integral_separated_contDiff_smoothPeriodic`, and `ae_eq_zero_of_integral_c1PeriodicTest_interiorTime`.
   - Proved `HasWeakTimeDeriv.unique`, `HasWeakSpaceDeriv.unique`, and `valueMap_injective`.

## What Mathlib Replaced

- `ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff`) replaced custom 1D mollification on `(0, T)`.
- `MeasureTheory.ae_eq_zero_of_forall_setIntegral_isOpen_eq_zero` together with `IsTopologicalBasis.prod` (`isTopologicalBasis_isOpen`) proved product-measure test separation from separated time-space integrals.
- `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` and `MeasureTheory.IntervalIntegrable.ae_hasDerivAt_integral` supplied the fibrewise fundamental theorem of calculus and integration by parts.
- `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` on `volume.restrict (uIoc a b)` handled the 1D Hölder step uniformly for `1 < p < ∞`, while `MeasureTheory.Integrable.absolutelyContinuousOnInterval_intervalIntegral` handled `p = 1` continuity.

## Line Counts

| File | Lines | Max Line Width |
|---|---:|---:|
| `lean/AnalysisBase/Sobolev/Cylinder.lean` | 797 | 100 |
| `lean/AnalysisBase/Sobolev/CylinderTrace.lean` | 299 | 99 |
| `lean/AnalysisBase/Sobolev/CylinderGreen.lean` | 479 | 99 |
| `lean/AnalysisBase/Sobolev/CylinderRepresentative.lean` | 972 | 100 |
| `lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean` | 643 | 100 |
| **Total** | **3,190** | **100** |

## Surprises and Technical Notes

- **Bypassing Bochner measurability into $L^\infty(\mathbb{T}^d)$:** Using the scalar primitive `scalarTerminalPrimitive T g (t, x) = -∫ s in t..T, g (s, x)` and Tonelli (`lintegral_prod_symm`) avoids constructing a strongly measurable curve `(0, T) → L^p(\mathbb{T}^d)`, which would fail for $p = \infty$ due to non-separability of $L^\infty(\mathbb{T}^d)$. Consequently, every theorem in `CylinderRepresentative.lean` and `CylinderTraceTheorem.lean` holds for all $1 \le p \le \infty$ (`[Fact (1 ≤ p)]`), with Lipschitz time continuity when $p = \infty$ (`1 - p.toReal⁻¹ = 1 > 0`).
- **Pre-existing compilation fixes in `CylinderGreen.lean`:** Four minor API drift issues in `CylinderGreen.lean` on the starting branch (`Continuous.prodMk_left` vs `Continuous.Prod.mk`, `Prod.swap` dot-notation in `Continuous.comp`, `HasFiniteIntegral.of_bounded` universe argument, and explicit type annotation for `Integrable.mul_of_top_left`) were repaired so that `CylinderGreen` builds cleanly.
- **No model obstruction:** The hybrid model `ℝ × UnitAddTorus (Fin d)` with `C1PeriodicTest d` did not block any of the five objectives.

## Checks Run

- `git branch --show-current` → `work/SLICE-TRACE`
- `lake build AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderGreen AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderTraceTheorem check_axioms` → passed (0 errors)
- `lake exe check_axioms AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderGreen AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderTraceTheorem` → `check_axioms: OK (567 declarations)`
