# Report: CYLINDER-TIME-REGULARIZATION

- **Branch:** `work/CYLINDER-TIME-REGULARIZATION`
- **Packet:** `CYLINDER-TIME-REGULARIZATION` (`ONE-SIDED-TIME-MOLLIFIERS`, `CYLINDER-TERMINAL-TRACE`)
- **Files created:**
  - `lean/AnalysisBase/TimeSpaces/OneSidedMollifier.lean` (1,498 lines; 10 public definitions/structures, 47 public theorems, 0 `sorry`)
  - `lean/AnalysisBase/Sobolev/CylinderTerminalTrace.lean` (749 lines; 4 public definitions, 27 public theorems, 0 `sorry`)
  - `docs/proposals/CYLINDER-TIME-REGULARIZATION.md` (proof-first proposal covering all 88 public declarations across 11 non-colliding note names)
  - `delegated/CYLINDER-TIME-REGULARIZATION/REPORT.md`
- **Untouched allowed files:** `bibliography/proposed.bib` (no new bibliography keys were needed; all cited keys `GilTru`, `evansPartialDifferentialEquations2010`, `brezisFunctionalAnalysisSobolev2010` are already in `bibliography/mfgv10_nn.bib`).

## 1. What Was Stated and Proved

### `ONE-SIDED-TIME-MOLLIFIERS` (`AnalysisBase.TimeSpaces.OneSidedMollifier`)
- Defined `OneSidedTimeKernel` (smooth nonnegative unit-mass kernels supported in `(0, 1)`), the canonical kernel `standardOneSidedTimeKernel` supported in `[1/4, 3/4] ⊂ (0, 1)`, rescalings `scaled` ($\psi_\rho(t) = \rho^{-1}\psi(t/\rho)$) and `reflected` ($\check{\psi}_\rho(t) = \psi_\rho(-t)$), and zero-extended forward/backward time mollifiers on `(0, T)` (`zeroExtendTime`, `forwardTimeMollify`, `backwardTimeMollify`) and on `(0, T) × 𝕋^d` (`cylinderZeroExtend`, `cylinderForwardTimeMollify`, `cylinderBackwardTimeMollify`).
- Proved kernel support, nonnegativity, mass-1 normalization, and scaled `L¹` derivative identities `∫ |ψ_ρ'| = ∫ |ψ̌_ρ'| = (∫ |ψ'|) / ρ`.
- Proved `C^∞` smoothness in time and exact classical time derivatives `∂ₜ(ψ_ρ ⋆ₜ f̃) = (ψ_ρ)' ⋆ₜ f̃` (`contDiff_*`, `hasDerivAt_*`, `ae_contDiff_cylinder*`), and proved agreement of `cylinderForwardTimeMollify` / `cylinderBackwardTimeMollify` with `AnalysisBase.Sobolev.timeSmooth`.
- Proved adjointness on `(0, T)` for any continuous bilinear pairing `B : E →L[ℝ] F →L[ℝ] G` of integrable Banach-valued functions (`integral_bilinear_forwardTimeMollify_eq`), scalar `L¹(0, T)` (`integral_forwardTimeMollify_mul_eq`), and Hölder-conjugate exponents on `(0, T) × 𝕋^d` (`cylinder_integral_forwardTimeMollify_mul_eq`).
- Proved support preservation in both directions on both `(0, T)` and `(0, T) × 𝕋^d` (`[0, T)` with forward vs. backward mollification, and `(0, T]` with backward vs. forward mollification).
- Proved `L^p` contractions (`1 ≤ p ≤ ∞`) and `L^p` time-derivative bounds `‖∂ₜ(M_ρ f)‖_p ≤ ((∫ |ψ'|) / ρ) ‖f‖_p` (`1 ≤ p ≤ ∞`) both on `(0, T)` and on `(0, T) × 𝕋^d`.
- Proved `L^p` convergence as `ρ → 0⁺` for `1 ≤ p < ∞` both on `(0, T)` (`tendsto_eLpNorm_*_sub`) and on `(0, T) × 𝕋^d` (`tendsto_eLpNorm_cylinder*_sub`), via 1D `Lp` translation continuity combined with Tonelli's theorem and dominated convergence across spatial slices `x ∈ 𝕋^d`.

### `CYLINDER-TERMINAL-TRACE` (`AnalysisBase.Sobolev.CylinderTerminalTrace`)
- Defined time reversal on the cylinder (`timeReverseMap`), on periodic `C¹` tests (`timeReverseTest`), and on `SobolevGraph d T p` (`timeReverseSobolev : SobolevGraph d T p ≃ₗᵢ[ℝ] SobolevGraph d T p`), proving measure preservation, weak time-derivative negation, weak spatial-derivative preservation, and exchange of `sliceTrace`, `initialTrace`, and `terminalTrace` at `s` and `T - s`.
- Defined `terminalSlice u : SpatialLp d p` symmetrically with `AnalysisBase.Spec.Sobolev.CylinderTrace.initialSlice` via `canonicalRep T (u.1 none) (u.1 (some none)) (T, ·)` (proving its `MemLp` guard for all `0 ≤ T`), and proved agreement with `terminalTrace hT p u` and `initialSlice (timeReverseSobolev T p u)`, the trace norm bound `norm_terminalSlice_le`, existence and uniqueness via `IsTimeRepresentative` (`exists_unique_terminalTrace_of_hasWeakTimeDeriv`, `exists_unique_terminalSlice`), and integral-identity uniqueness (`terminalSlice_unique_of_integral_eq`).
- Proved agreement with `fun x => f (T, x)` (`torusMeasure d`-a.e.) whenever `u.1 none` (or a `HasWeakTimeDeriv` pair) agrees a.e. with a function continuous on `[a, T] × 𝕋^d` (`0 ≤ a < T`) or `[0, T] × 𝕋^d`, and proved `terminalSlice_c1` recovering `fun x => φ.toCylinder (T, x)` for `C1PeriodicTest d`.
- Proved full integration by parts in time retaining both `terminalSlice` and `initialSlice` against arbitrary `C1PeriodicTest d` (`cylinder_time_integration_by_parts_c1`) and for arbitrary Hölder-conjugate Sobolev pairs `u : SobolevGraph d T p`, `v : SobolevGraph d T q` (`cylinder_time_integration_by_parts_sobolev`).

## 2. Generalizations

- **`ONE-SIDED-TIME-MOLLIFIERS`:** All 1D results are stated for functions valued in an arbitrary real normed/Banach space `E` (completeness required only where Bochner/Young/Minkowski integration is used); bilinear adjointness uses an arbitrary continuous bilinear map `B : E →L[ℝ] F →L[ℝ] G`; cylinder adjointness covers general Hölder-conjugate exponents `[ENNReal.HolderTriple p q 1]` (`1 ≤ p, q ≤ ∞`, not only `L²`); `L^p` contraction and derivative bounds cover all `1 ≤ p ≤ ∞`; support preservation handles both endpoint directions `[0, T)` and `(0, T]`. The `p ≠ ⊤` hypothesis is kept in `L^p` convergence because `L^∞` convergence fails for discontinuous functions in `L^∞`.
- **`CYLINDER-TERMINAL-TRACE`:** Trace existence, uniqueness, continuous agreement, and `C¹` Green formula hold for all `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`); `memLp_canonicalRep_terminal_slice` requires only `0 ≤ T`, while `0 < T` is kept where slice-representation / Poincaré-type time averages divide by `T`; continuous agreement is stated on any right-closed end segment `Icc a T ×ˢ univ` (`0 ≤ a < T`); integration by parts is also extended to arbitrary Hölder-conjugate Sobolev pairs `u : SobolevGraph d T p`, `v : SobolevGraph d T q`.

## 3. Reused Mathlib and Library Infrastructure

- **Mathlib:** `MeasureTheory.convolution` (`ContDiffBump.normed`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasDerivAt_convolution_left`), `Continuous.compMeasurePreservingLp` (1D time shifts), `tendsto_lintegral_filter_of_dominated_convergence'`, `Measure.measurePreserving_sub_left`, `measurePreserving_add_right`, and `integral_integral_swap`.
- **Library:**
  - `AnalysisBase.Lp.Young.young_convolution` (Young's inequality for `convolution`)
  - `AnalysisBase.Lp.MinkowskiIntegral.lintegral_Lp_lintegral_le` (Minkowski's integral inequality for `L^p` norm estimates in 1D convergence and cylinder `L^p` bounds)
  - `AnalysisBase.Sobolev.CylinderSmoothing.timeSmooth` (linked explicitly via `cylinder*_eq_timeSmooth`)
  - `AnalysisBase.Spec.Sobolev.Cylinder` (`cylinderMeasure`, `C1PeriodicTest`, `HasWeakTimeDeriv`, `HasWeakSpaceDeriv`, `SobolevGraph`)
  - `AnalysisBase.Spec.Sobolev.CylinderTrace` (`SpatialLp`, `terminalTraceFun`, `canonicalRep`, `initialSlice`)
  - `AnalysisBase.Sobolev.CylinderTraceTheorem` (`sobolevTimeRep`, `sliceTrace`, `terminalTrace`, `initialTrace`, `terminalTrace_ae_eq`, `sliceTrace_c1`, `sobolev_time_green`, `c1SobolevGraph`)
- **TauCeti:** Not used or imported.

## 4. What Is Left

None. All goals for both `ONE-SIDED-TIME-MOLLIFIERS` and `CYLINDER-TERMINAL-TRACE` are proved without `sorry` and matched character-for-character by `docs/proposals/CYLINDER-TIME-REGULARIZATION.md`.

## 5. New Public Definitions Requiring Approval

None of these are in `Spec/`. All 14 new public definitions/structures live in the two library modules and await owner review:

1. `AnalysisBase.TimeSpaces.OneSidedMollifier.OneSidedTimeKernel` (structure)
2. `AnalysisBase.TimeSpaces.OneSidedMollifier.standardOneSidedTimeKernel`
3. `AnalysisBase.TimeSpaces.OneSidedMollifier.OneSidedTimeKernel.scaled`
4. `AnalysisBase.TimeSpaces.OneSidedMollifier.OneSidedTimeKernel.reflected`
5. `AnalysisBase.TimeSpaces.OneSidedMollifier.zeroExtendTime`
6. `AnalysisBase.TimeSpaces.OneSidedMollifier.forwardTimeMollify`
7. `AnalysisBase.TimeSpaces.OneSidedMollifier.backwardTimeMollify`
8. `AnalysisBase.TimeSpaces.OneSidedMollifier.cylinderZeroExtend`
9. `AnalysisBase.TimeSpaces.OneSidedMollifier.cylinderForwardTimeMollify`
10. `AnalysisBase.TimeSpaces.OneSidedMollifier.cylinderBackwardTimeMollify`
11. `AnalysisBase.Sobolev.CylinderTerminalTrace.timeReverseMap`
12. `AnalysisBase.Sobolev.CylinderTerminalTrace.timeReverseTest`
13. `AnalysisBase.Sobolev.CylinderTerminalTrace.timeReverseSobolev`
14. `AnalysisBase.Sobolev.CylinderTerminalTrace.terminalSlice`

## 6. Verification

- **Combined build:** `python3 tools/mfg.py with-slot --light --purpose "Final build CYLINDER-TIME-REGULARIZATION" -- lake build AnalysisBase.TimeSpaces.OneSidedMollifier AnalysisBase.Sobolev.CylinderTerminalTrace check_axioms` -> exit 0 (`Build completed successfully (9077 jobs)`), zero errors and zero new warnings in either module (aside from the repository-wide `consider adding module` notice).
- **Axiom checks:**
  - `python3 tools/mfg.py with-slot --light --purpose "Check axioms CylinderTerminalTrace" -- lake exe check_axioms AnalysisBase.Sobolev.CylinderTerminalTrace` -> exit 0 (`check_axioms: OK (665 declarations)`).
  - `python3 tools/mfg.py with-slot --light --purpose "Check axioms OneSidedMollifier" -- lake exe check_axioms AnalysisBase.TimeSpaces.OneSidedMollifier` -> exit 0 (`check_axioms: OK (862 declarations)`).
  - `python3 tools/mfg.py with-slot --light --purpose "Check axioms CYLINDER-TIME-REGULARIZATION" -- lake exe check_axioms AnalysisBase.TimeSpaces.OneSidedMollifier AnalysisBase.Sobolev.CylinderTerminalTrace` -> exit 0 (`check_axioms: OK (1012 declarations)`).
- **Proposal signature & note-name verification:** Python check against `docs/proposals/CYLINDER-TIME-REGULARIZATION.md` confirmed 88/88 public declarations matched character-for-character (`Missing: []`, `Extra: []`, `Mismatched: 0`) and 11/11 proposed note names had 0 collisions with the 1,082 existing notes in `vault/`.
- **Preflight:** `python3 tools/mfg.py preflight` -> exit 0 (`Pre-flight: no problems found`, with 1 non-failing advisory warning that `lean/AnalysisBase/TimeSpaces/OneSidedMollifier.lean` has 1,498 lines, over ~1,000).

## 7. Notes and Uncertainties

- `lean/AnalysisBase/TimeSpaces/OneSidedMollifier.lean` is 1,498 lines: this clears `preflight`'s 1,500-line hard limit and triggers the non-failing `> 1000` line advisory warning (`consider splitting it`). It can cleanly be split into 1D (`(0, T)`) and cylinder (`(0, T) × 𝕋^d`) modules later if desired.
- Note that in `OneSidedTimeKernel`, `tsupport ψ ⊆ Ioo 0 1` enforces compact support strictly inside `(0, 1)` rather than merely `[0, 1]`. This is satisfied by standard bumps such as `standardOneSidedTimeKernel` on `[1/4, 3/4]` and yields compact support strictly inside `(0, T)` (rather than merely `[0, T)`) when mollifying functions supported in `[0, T)`.
- Full `mfg.py check` was intentionally not run per task instructions (reserved for landing).
