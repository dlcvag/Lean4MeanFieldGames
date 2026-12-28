# Report: `TRAN-EVALUATION-CONES`

## Summary

All six items requested in `TASK.md` from Sections 6.1 and 6.2 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-convextorus.tex`, lines 19–24, 105–143, 161–192, 318–328, 408–424) have been stated in `docs/proposals/TRAN-EVALUATION-CONES.md` and proved without `sorry` in `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean` (namespace `PDEBase.HamiltonJacobi`).

## What Was Stated and Proved

1. **Hamiltonian `H_φ` (`chapter-convextorus.tex`, lines 19–24, 105–110):**
   - `evalHamiltonian_attained`: for `h > 0` and `φ` continuous on `ℝⁿ × closedBall 0 h` and `ℤⁿ`-periodic in `y`, the supremum `evalHamiltonian h φ y p` is attained at some `v ∈ closedBall 0 h`.
   - `evalHamiltonian_properties`: `H_φ` is continuous on `ℝⁿ × ℝⁿ`, `ℤⁿ`-periodic in `y`, convex in `p`, and satisfies `IsCoerciveStaticHamiltonian (evalHamiltonian h φ)` (including uniform coercivity `⨅ y, H_φ(y, p) → +∞` as `‖p‖ → ∞`).
2. **Auxiliary Lipschitz bound for periodic coercive subsolutions:**
   - `staticViscositySubsolution_lipschitz_of_coercive_periodic`: for any `λ : ℝ` and `IsCoerciveStaticHamiltonian H`, every continuous `ℤⁿ`-periodic static viscosity subsolution `u` of `λ u + H(y, Du) ≤ 0` on `ℝⁿ` is globally Lipschitz.
3. **Lemma 6.1 (`lem: F lam convex`, `chapter-convextorus.tex`, lines 116–118, 161–180):**
   - `convex_evalSet`: for `h > 0` and `λ > 0`, `evalSet h lam` (`F_λ`) is `Convex ℝ`.
4. **Lemma 6.2 (`lem: G z lam cone`, `chapter-convextorus.tex`, lines 126–128, 183–192):**
   - `evalCone_isConvexCone`: for `h > 0`, `λ > 0`, and `z ∈ ℝⁿ`, `evalCone h z lam` (`G_{z,λ}`) is convex, contains `0`, and is closed under multiplication by `s ≥ 0`.
5. **Lemma 6.5 (`lem: F0 G0`, `chapter-convextorus.tex`, lines 318–328):**
   - `evalSetZero_convex_and_evalConeZero_isConvexCone`: for `h > 0`, `evalSetZero h` (`F_0`) is convex, and `evalConeZero h` (`G_0`) is a convex cone containing `0`.
6. **Proposition 6.7 (`prop: further on dual of G0`, `chapter-convextorus.tex`, lines 408–424):**
   - `grad_inner_mem_evalConeZero`: for `h > 0` and `ℤⁿ`-periodic `ψ ∈ C²(ℝⁿ)`, both `(y, v) ↦ ⟪v, ∇ψ(y)⟫` and its negative belong to `evalConeZero h`.
   - `linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero`: every `ℝ`-linear functional `Λ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ` nonnegative on `evalConeZero h` vanishes on `(y, v) ↦ ⟪v, ∇ψ(y)⟫`.
7. **Nonnegativity remark (`chapter-convextorus.tex`, lines 140–143, 334):**
   - `pair_zero_mem_evalSet_of_nonneg`: for every `φ ∈ PeriodicContinuousBall n h` with `φ ≥ 0` on `ℝⁿ × closedBall 0 h`, `(φ, 0) ∈ evalSet h lam` (for every `λ : ℝ`).
   - `linearMap_nonneg_of_nonneg_on_evalCone`: every `ℝ`-linear functional `Λ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ` nonnegative on `evalCone h z lam` is nonnegative on every nonnegative `f ∈ PeriodicContinuousBall n h`.

## Reuse vs. New Proofs and Deviations from the Book's Proof

- **Reused from the library:**
  - `AnalysisBase.Domains.IsPeriodic` (`AnalysisBase/Spec/Domains/Torus.lean`).
  - `PDEBase.HamiltonJacobi.IsStaticViscositySubsolution` and `isStaticViscositySubsolution_of_contDiffOn` (`StaticViscosity.lean`).
  - `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian` and `IsCoerciveStaticHamiltonian.exists_norm_le_of_le` (`StaticLipschitz.lean`).
  - `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le` (`SupergradientLipschitz.lean`).
  - `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_ae_of_convex` (Theorem 2.32, `ConvexSubsolutions.lean`).
- **What `StaticLipschitz.lean` did not cover:** `staticViscosity_lipschitz_of_coercive` requires a full static viscosity *solution* (both sub- and supersolution) with `λ = 1`. Here we have only a continuous periodic *subsolution* with arbitrary `λ : ℝ`, so we proved `staticViscositySubsolution_lipschitz_of_coercive_periodic` directly from boundedness of continuous periodic functions, `IsCoerciveStaticHamiltonian.exists_norm_le_of_le`, and `lipschitzWith_of_forall_isSupergradient_norm_le`.
- **Full convex combinations instead of midpoints:** In Lemma 6.1, Tran checks only the midpoint `((φ₁ + φ₂)/2, (u₁ + u₂)/2)`, which would require closedness of `F_λ` to infer full convexity. Following `TASK.md`, we performed the exact same a.e. joint-convexity computation for arbitrary `a, b ≥ 0` with `a + b = 1`, yielding Mathlib's `Convex ℝ` directly.

## New Definitions (Require Owner Approval)

All new definitions live in `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean` (never under `Spec/`):
1. `PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall`
2. `PDEBase.HamiltonJacobi.PeriodicContinuousBall`
3. `PDEBase.HamiltonJacobi.evalHamiltonian`
4. `PDEBase.HamiltonJacobi.evalSet`
5. `PDEBase.HamiltonJacobi.evalCone`
6. `PDEBase.HamiltonJacobi.evalSetZero`
7. `PDEBase.HamiltonJacobi.evalConeZero`

## Misprints Found

None found in the referenced lines of `chapter-convextorus.tex`.

## Remaining Work / Uncertainties

None.

## Verification

- `lake build PDEBase.HamiltonJacobi.EvaluationCones check_axioms`: passed (`Build completed successfully (9067 jobs)`, 0 errors, 0 linter warnings on `EvaluationCones.lean`).
- `lake exe check_axioms PDEBase.HamiltonJacobi.EvaluationCones`: `check_axioms: OK (358 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23483 declarations in 1066 modules)`, `check_axioms: OK (18770 declarations)`, `coherence: 986 notes, 0 problems`).
