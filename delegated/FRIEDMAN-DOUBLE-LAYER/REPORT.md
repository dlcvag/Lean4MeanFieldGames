# Report: FRIEDMAN-DOUBLE-LAYER

## Summary

Formalized A. Friedman, *Foundations of Modern Analysis* (Dover, 1982, citekey `friedmanFoundationsModernAnalysis1982`), Section 5.4, eq. (5.4.6) and Theorem 5.4.2 (printed pp. 198–199) in `lean/PDEBase/Elliptic/DoubleLayerDirichlet.lean` (namespace `PDEBase.Elliptic`, 1,497 lines, 0 `sorry`), and wrote the proposal in `docs/proposals/FRIEDMAN-DOUBLE-LAYER.md`.

### What is proved

- **Kernel & potential (`Section 1`–`3`)**:
  - `doubleLayerKernel` and `doubleLayerKernel_eq_fderiv`: identification with `(2π)⁻¹ fderiv ℝ (fun z => ‖x - z‖⁻¹) y (ν y)`.
  - `doubleLayerPotential` and `harmonicOnNhd_doubleLayerPotential`: differentiating twice under the integral sign shows `doubleLayerPotential S ν σ μ` is harmonic (`HarmonicOnNhd`) on `Sᶜ` for compact `S`, continuous `ν` on `S`, finite measure `σ`, and `μ ∈ C(S, ℝ)`.
  - `continuousOn_doubleLayerKernel_of_isC2Domain` and `exists_doubleLayerKernel_bound_of_isC2Domain`: for any nonempty `IsC2Domain Ω` in `ℝ³`, `doubleLayerKernel (outerNormal Ω)` is continuous off the diagonal on `frontier Ω × frontier Ω` and satisfies `|K(x, y)| ≤ C ‖x - y‖^(-1)`.
- **Surface measure growth & compact weakly singular integral operator (`Section 4`–`5`)**:
  - `HasUpperGrowth` and `hasUpperGrowth_boundaryMeasure`: bounded open `Ω ⊆ ℝ³` with `HasLipschitzBoundary Ω` satisfies `HasUpperGrowth (frontier Ω) (boundaryMeasure Ω) 2`.
  - `surfaceWeaklySingularOp`, `surfaceWeaklySingularOp_apply`, and `isCompactOperator_surfaceWeaklySingularOp`: surface-measure variant of Friedman Theorem 5.4.1 on `C(S, ℝ)` via continuous truncated kernels and Arzelà–Ascoli.
- **Eq. (5.4.6) and Theorem 5.4.2 (`Section 6`)**:
  - `exists_unique_dirichlet_doubleLayer`: combining `isCompactOperator_surfaceWeaklySingularOp` with `fredholm_alternative` (applied to `-g` so eq. (5.4.6) reads `μ(x₀) = -g(x₀) + ∫_{∂Ω} K(x₀, y) μ(y) dσ(y)`) and `harmonic_dirichlet_uniqueness` yields existence and uniqueness of both the density solving eq. (5.4.6) and the harmonic Dirichlet solution `u` extending continuously to `closure Ω` with boundary values `g`.
  - `exists_unique_dirichlet_doubleLayer_isC2Domain`: specialization to nonempty `IsC2Domain Ω` with `HasLipschitzBoundary Ω`, `σ = boundaryMeasure Ω`, and `ν = outerNormal Ω`, discharging the `2`-dimensional measure growth and `‖x - y‖⁻¹` kernel singularity directly.

### Named hypotheses awaiting downstream potential theory

1. `HasDoubleLayerJumpRelation Ω ν σ`: interior boundary limit `-μ x₀ + ∫_{∂Ω} K(x₀, y) μ(y) dσ(y)` (Friedman §5.4, p. 198; solid-angle / Gauss integral identity on `C²` boundaries is not yet formalized in Mathlib/`AnalysisBase`).
2. Non-eigenvalue hypothesis `hnoeig`: `λ = 1` is not an eigenvalue of `μ ↦ ∫_{∂Ω} K(·, y) μ(y) dσ(y)` on `C(∂Ω, ℝ)`.

### New public definitions flagged for owner approval

- `PDEBase.Elliptic.doubleLayerKernel`
- `PDEBase.Elliptic.doubleLayerPotential`
- `PDEBase.Elliptic.HasUpperGrowth`
- `PDEBase.Elliptic.surfaceWeaklySingularOp`
- `PDEBase.Elliptic.HasDoubleLayerJumpRelation`

(None touch `Spec/`, `Interface/`, or existing challenges; public signatures in `docs/proposals/FRIEDMAN-DOUBLE-LAYER.md` were programmatically verified character-for-character against `lean/PDEBase/Elliptic/DoubleLayerDirichlet.lean`.)

## Verification

- `wc -l lean/PDEBase/Elliptic/DoubleLayerDirichlet.lean`: `1497` lines (< 1,500 lines; all lines ≤ 100 columns).
- `python3 tools/mfg.py preflight`: exited `0` (`Pre-flight: no problems found`).
- `python3 tools/mfg.py with-slot --light --purpose "Build and axiom-check DoubleLayerDirichlet" -- sh -c 'lake build PDEBase.Elliptic.DoubleLayerDirichlet check_axioms && lake exe check_axioms PDEBase.Elliptic.DoubleLayerDirichlet'`:
  - Exited `0`: `Build completed successfully (9232 jobs).` and `check_axioms: OK (902 declarations)`.
  - Zero errors and zero warnings on `lean/PDEBase/Elliptic/DoubleLayerDirichlet.lean` beyond the repo-wide `import Mathlib` module-system notice.
- Read-only `mfg` checks (`mfg.source_problems`, `mfg.import_problems`, `mfg.structure_problems`): all `[]`.
- Forbidden/deprecated token grep (`sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `extern`, `dif_pos`, `if_pos`, `if_neg`, `dif_neg`, `integral_finset_sum`): `NO_FORBIDDEN_OR_DEPRECATED`.
- Signature match check between `docs/proposals/FRIEDMAN-DOUBLE-LAYER.md` and `lean/PDEBase/Elliptic/DoubleLayerDirichlet.lean`: `ALL_PUBLIC_SIGNATURES_MATCH_EXACTLY` (14 public declarations).
