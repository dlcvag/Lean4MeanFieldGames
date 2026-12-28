# Report: `PARABOLIC-SCHAUDER-CONSTANT-COEFFICIENTS`

Branch: `work/PARABOLIC-SCHAUDER-CONSTANT-COEFFICIENTS`
Workspace: `~/WorkLocal/lean4mfg/delegated/PARABOLIC-SCHAUDER-CONSTANT-COEFFICIENTS`

All six task goals are proved in full without `sorry`, custom axioms, or metaprogramming, and the corresponding proposal document has been written to `docs/proposals/PARABOLIC-SCHAUDER-CONSTANT-COEFFICIENTS.md` with character-for-character Lean signatures matching every public declaration across both Lean modules.

---

## 1. What Was Stated and Proved

### A. `lean/PDEBase/Parabolic/HeatPotentialsHessianHolder.lean` (1,092 lines — Goals 2 and 3, 10 public theorems)

1. **`deriv_fderiv_fderiv_heatCauchy_time_props`** — Continuity on `(0, ∞)` and differentiability at every `τ > 0` of `r ↦ ∂_r (D_x² (heatCauchy g · r)(x))` with operator norm bound `≤ n * ‖iteratedFDeriv ℝ 4 (fun z => heatCauchy g z τ) x‖` (using the heat PDE and fourth-order spatial derivatives).
2. **`norm_fderiv_fderiv_heatDuhamel_space_sub_le`** — Spatial difference estimate for `D_x² (heatDuhamel f · t)` under `IsHolderForcingOn T α f M H` (`0 < α < 1`, no time continuity assumed on `f`), with explicit constant `((4 / α) * heatKernelDerivMoment n 2 α + (2 / (1 - α)) * heatKernelDerivMoment n 3 α) * H * ‖x₁ - x₂‖ ^ α` obtained by splitting the Duhamel integral at `‖x₁ - x₂‖²`.
3. **`holderWith_fderiv_fderiv_heatDuhamel_space`** — `HolderWith C α` packaging on `EuclideanSpace ℝ (Fin n)` with explicit constant `C : ℝ≥0`.
4. **`norm_fderiv_fderiv_heatDuhamel_time_sub_le`** — Temporal difference estimate for `D_x² (heatDuhamel f · t)(x)` for `0 < α < 2` (`0 ≤ t₁ ≤ t₂ ≤ T`), with explicit constant `((6 / α) * heatKernelDerivMoment n 2 α + (2 * n / (2 - α)) * heatKernelDerivMoment n 4 α) * H * (t₂ - t₁) ^ (α / 2)`.
5. **`holderOnWith_fderiv_fderiv_heatDuhamel_time`** — `HolderOnWith C (α / 2)` packaging on `Icc 0 T` for `0 < α < 2`.
6. **`holderOnWith_fderiv_fderiv_heatDuhamel_parabolicSlab`** — Parabolic `HolderOnWith C α` bound on `parabolicSlab n T` (`0 < α < 1`) with constant depending only on `n`, `α`, and `H` (independent of `T` and `M`).
7. **`heatDuhamel_hasDerivWithinAt_Icc`** — Endpoint time derivative `HasDerivWithinAt (fun s => heatDuhamel f x s) (f x t + Δ_x (heatDuhamel f · t) x) (Icc 0 T) t` for all `t ∈ Icc 0 T` (`0 < α < 2`, `0 < T`, when `s ↦ f y s` is `ContinuousOn` `[0, T]`).
8. **`heatDuhamel_hasDerivWithinAt_zero`** — Initial right derivative `HasDerivWithinAt (fun s => heatDuhamel f x s) (f x 0) (Icc 0 T) 0` (`0 < α < 2`).
9. **`heatSemigroupExt_hasDerivWithinAt_Icc`** — Endpoint time derivative `HasDerivWithinAt (fun s => heatSemigroupExt 1 g (x, s)) (Δ_x (heatSemigroupExt 1 g (·, t)) x) (Icc 0 T) t` for all `t ∈ Icc 0 T` (`0 < α ≤ 2`, `0 < T`).
10. **`heatSemigroupExt_hasDerivWithinAt_zero`** — Initial right derivative `HasDerivWithinAt (fun s => heatSemigroupExt 1 g (x, s)) (Δ g x) (Icc 0 T) 0` (`0 < α ≤ 2`).

**Why Goal 3 is placed in `HeatPotentialsHessianHolder.lean`:** Placing both Goal 2 (Duhamel Hessian Hölder regularity) and Goal 3 (endpoint time derivatives on `Icc 0 T`) in `HeatPotentialsHessianHolder.lean` keeps `SchauderConstantCoefficients.lean` at 1,495 lines (strictly below the 1,500-line preflight limit) while keeping `HeatPotentialsHessianHolder.lean` at 1,092 lines and close to the heat-kernel calculus helpers used by both goals.

### B. `lean/PDEBase/Parabolic/SchauderConstantCoefficients.lean` (1,495 lines — Goals 1, 4, 5, 6; 5 public defs, 15 public theorems)

Goal 1 bridges (`add_clampTime_mem`, `toParabolicPoint`, `holderWith_toParabolicPoint`, `parabolicHolderOfSlab`, `shiftForcing`, `e2Equiv`, `ck2_*`, `heatSemigroupExt_*`) are `private` helpers supporting Goal 4–6. The 20 public declarations are:

1. **`constParabolicOp`** (`def`, new) — `ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ →L[ℝ] ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ` defined as `timeDerivL - ∑ i j, A i j • dirSecondDerivHolderL (eᵢ) (eⱼ)`.
2. **`constParabolicOp_apply`** (`@[simp] theorem`) — Pointwise evaluation formula `constParabolicOp A u p = u.dt p - ∑ i j, A i j * u.hess p eᵢ eⱼ`.
3. **`constParabolicOp_one_apply`** (`theorem`) — Identity specialization `constParabolicOp 1 u p = u.dt p - ∑ i, u.hess p eᵢ eᵢ`.
4. **`constParabolicOp_eq_parabolicOp`** (`theorem`) — For `hα : α ≤ 1`, equality with `ParabolicC2HolderSpace.parabolicOp hα (fun i j => holderSpace_const (A i j)) 0 0`.
5. **`heat_parabolicC2Holder_exists_estimate`** (`theorem`, Goal 4) — Existence and Schauder estimate `‖u‖ ≤ C * (‖f‖ + ‖g‖)` for `constParabolicOp 1 u = f`, `traceAt t₀ u = g`, with `C ≥ 0` depending only on `n`, `α`, and `T_max` (`0 < α < 1`, `t₀ < t₁`, `t₁ - t₀ ≤ T_max`).
6. **`heat_parabolicC2Holder_unique`** (`theorem`, Goal 5) — Uniqueness in `ParabolicC2HolderSpace` for `constParabolicOp 1` and `traceAt t₀` (`t₀ < t₁`), handling `n = 0` directly via FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`) and `n > 0` via `isHeatRegular_of_parabolicC2` and `heat_viscous_uniqueness`, then `ParabolicC2HolderSpace.ext_of_val_eq`.
7. **`heat_parabolicC2Holder_apriori`** (`theorem`, Goal 5) — Global a priori bound `‖u‖ ≤ C * (‖constParabolicOp 1 u‖ + ‖traceAt t₀ u‖)` with `C` depending only on `n`, `α`, `T_max`.
8. **`parabolicHolderSpace_compLinearEquiv`** (`def`, new, Goal 6) — Spatial linear pullback equivalence `≃L[ℝ]` on `ParabolicHolderSpace α E t₀ t₁ F`.
9. **`parabolicHolderSpace_compLinearEquiv_apply`** (`@[simp] theorem`, Goal 6) — Pointwise action `u ⟨L p.space, p.time⟩`.
10. **`norm_parabolicHolderSpace_compLinearEquiv_le`** (`theorem`, Goal 6) — Operator bound `≤ max 1 (‖L‖ ^ α) * ‖u‖`.
11. **`ckHolderSpace_compLinearEquiv`** (`def`, new, Goal 6) — Linear pullback equivalence `≃L[ℝ]` on `CkHolderSpace 2 α E F`.
12. **`ckHolderSpace_compLinearEquiv_apply`** (`@[simp] theorem`, Goal 6) — Pointwise action `g (L x)`.
13. **`norm_ckHolderSpace_compLinearEquiv_le`** (`theorem`, Goal 6) — Operator bound `≤ (1 + ‖L‖ + ‖L‖ ^ 2 + ‖L‖ ^ 2 * ‖L‖ ^ α) * ‖g‖`.
14. **`parabolicC2HolderSpace_compLinearEquiv`** (`def`, new, Goal 6) — Spatial linear pullback equivalence `≃L[ℝ]` on `ParabolicC2HolderSpace α E t₀ t₁ F`.
15. **`parabolicC2HolderSpace_compLinearEquiv_apply`** (`@[simp] theorem`, Goal 6) — Pointwise action `u ⟨L p.space, p.time⟩`.
16. **`norm_parabolicC2HolderSpace_compLinearEquiv_le`** (`theorem`, Goal 6) — Operator bound `≤ (1 + ‖L‖ + ‖L‖ ^ 2) * max 1 (‖L‖ ^ α) * ‖u‖`.
17. **`constParabolic_schauder_apriori`** (`theorem`, Goal 6) — Constant-coefficient uniform Schauder a priori estimate `‖u‖ ≤ C * (‖constParabolicOp A u‖ + ‖traceAt t₀ u‖)` for symmetric `A` with `lam ‖ξ‖² ≤ ξᵀ A ξ ≤ Lam ‖ξ‖²` (`lam > 0`), with `C` depending only on `n`, `α`, `lam`, `Lam`, `T_max`.
18. **`constParabolic_cauchy_existsUnique`** (`theorem`, Goal 6) — `∃!` solvability of `constParabolicOp A u = f` and `traceAt t₀ u = g` for symmetric `A` with `lam ‖ξ‖² ≤ ξᵀ A ξ` (`lam > 0`).
19. **`constParabolicOpEquiv`** (`def`, new, Goal 6) — Continuous linear equivalence `ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ ≃L[ℝ] ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ × CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ`.
20. **`constParabolicOpEquiv_apply`** (`@[simp] theorem`, Goal 6) — Evaluation `(constParabolicOp A u, traceAt t₀ u)`.

---

## 2. Setting Adaptations and Generalizations

- **Strict interval `t₀ < t₁`:** Kept in every global Cauchy/uniqueness theorem (`heat_parabolicC2Holder_exists_estimate`, `heat_parabolicC2Holder_unique`, `heat_parabolicC2Holder_apriori`, `constParabolic_schauder_apriori`, `constParabolic_cauchy_existsUnique`, `constParabolicOpEquiv`) because `ParabolicC2HolderSpace.ext_of_val_eq` requires `t₀ < t₁` (`u.dt` is undetermined at `t₀ = t₁`).
- **Library norm convention:** `ParabolicC2HolderSpace` uses `‖val‖ + ‖grad‖ + ‖hess‖ + ‖dt‖`; as noted in `TASK.md`, the $(1+\alpha)/2$ time seminorm of `u.grad` in `Lad`'s $C^{2+\alpha,1+\alpha/2}$ norm is bounded a posteriori by `norm_spaceDeriv_time_sub_le`.
- **Exponent range generalizations:** `norm_fderiv_fderiv_heatDuhamel_time_sub_le`, `holderOnWith_fderiv_fderiv_heatDuhamel_time`, `heatDuhamel_hasDerivWithinAt_Icc`, and `heatDuhamel_hasDerivWithinAt_zero` are stated and proved for `0 < α < 2`; `heatSemigroupExt_hasDerivWithinAt_Icc` and `heatSemigroupExt_hasDerivWithinAt_zero` hold for `0 < α ≤ 2`. (Also `heat_parabolicC2Holder_unique` holds for all `α : ℝ≥0`.)
- **Zero dimension `n = 0` included:** `heat_parabolicC2Holder_unique` and all downstream theorems (`heat_parabolicC2Holder_apriori`, `constParabolic_schauder_apriori`, `constParabolic_cauchy_existsUnique`, `constParabolicOpEquiv`) hold for all `n : ℕ` including `n = 0`.
- **Arbitrary normed spaces for pullbacks:** `parabolicHolderSpace_compLinearEquiv`, `ckHolderSpace_compLinearEquiv`, `parabolicC2HolderSpace_compLinearEquiv`, and their `*_apply` / norm lemmas are stated for general `[NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]`.
- **Omitted redundant upper ellipticity bound in fixed-`A` theorems:** `constParabolic_cauchy_existsUnique` and `constParabolicOpEquiv` take a fixed symmetric matrix `A` with lower ellipticity bound `lam > 0`, and derive the upper bound `Lam` internally via `exists_upper_bound_of_isSymm` rather than requiring an unused `Lam` argument. `constParabolic_schauder_apriori` keeps explicit `lam` and `Lam` quantified before `t₀, t₁, A, u` for uniformity across matrices.

---

## 3. Reused Infrastructure (Library, Mathlib, TauCeti)

- **`AnalysisBase.Holder`:** `ParabolicHolderSpace`, `ParabolicC2HolderSpace`, `ParabolicSlab`, `CkHolderSpace`, `HolderSpace`, `holderSpace_compLipschitz`, `holderSpace_postCompCLM`, `holderSpace_evalCLM`, `holderSpace_const`, `ParabolicC2HolderSpace.timeDerivL`, `ParabolicC2HolderSpace.dirSecondDerivHolderL`, `ParabolicC2HolderSpace.traceAt`, `ParabolicC2HolderSpace.parabolicOp`, `ParabolicC2HolderSpace.ext_of_val_eq` (via `lean/AnalysisBase/Holder/ParabolicSpace.lean`, `CkSpace.lean`, `Interface/Holder.lean`).
- **`PDEBase.Parabolic`:** `heatKernel`, `heatCauchy`, `heatDuhamel`, `heatSemigroupExt`, `IsHolderForcingOn`, `IsHeatRegular`, `heat_viscous_uniqueness`, `heatKernelDerivMoment`, `integral_iteratedFDeriv_succ_heatKernel_eq_zero`, `integral_norm_iteratedFDeriv_heatKernel_mul_rpow`, `norm_iteratedFDeriv_succ_heatCauchy_le_holder`, `heatDuhamel_pde_holder`, `holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolicSlab`, `norm_fderiv_fderiv_heatDuhamel_le_T`, and `clampTime` helpers (from `Heat.lean`, `HeatKernel.lean`, `HeatKernelIntegrals.lean`, `HeatCauchy.lean`, `HeatSmoothing.lean`, `HeatBoundedDuhamel.lean`, `HeatDuhamelForcing/`, `HeatKernelDerivativeMoments.lean`, `HeatPotentialsHolder.lean`, `HeatCauchyMaximum.lean`).
- **Mathlib:** `Matrix.IsHermitian.eigenvectorBasis` and `eigenvalues` (replacing custom spectral diagonalization; avoided `CFC.sqrt` in favor of explicit eigenvector-basis scaling with exact `‖L‖ ≤ √(max Lam 0)` and `‖L⁻¹‖ ≤ (√lam)⁻¹` bounds), `continuousMultilinearCurryFin1`, `continuousMultilinearCurryRightEquiv'`, `HolderWith` / `HolderOnWith`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `ContinuousLinearEquiv.equivOfInverse`, `LinearEquiv.toContinuousLinearEquivOfBounds`.

---

## 4. New Public Definitions Requiring Owner Approval

Five new public definitions were introduced (all in `lean/PDEBase/Parabolic/SchauderConstantCoefficients.lean`; none under `Spec/`):
1. `PDEBase.Parabolic.constParabolicOp`
2. `PDEBase.Parabolic.parabolicHolderSpace_compLinearEquiv`
3. `PDEBase.Parabolic.ckHolderSpace_compLinearEquiv`
4. `PDEBase.Parabolic.parabolicC2HolderSpace_compLinearEquiv`
5. `PDEBase.Parabolic.constParabolicOpEquiv`

All helper lemmas and intermediate maps (e.g., `toParabolicPoint`, `parabolicHolderOfSlab`, `shiftForcing`, `e2Equiv`, `bilinearPrecompL`, `SPDSqrtData`, `buildSPDSqrtData`) are `private`.

---

## 5. What Is Left / Open Notes

- Nothing remains unproved: all 6 goals in `TASK.md` are proved without `sorry` or extra axioms.
- `bibliography/proposed.bib` was **not modified**: only existing keys (`Lad`, `GilTru`, `evansPartialDifferentialEquations2010`) were used.
- Both `.lean` files exceed 1,000 lines (`1,092` and `1,495`, strictly below `1,500`), generating the two non-blocking `preflight` advisory warnings below.
- This delegated clone contains no local `literature/` directory, so references to `Lad`, `GilTru`, and `evansPartialDifferentialEquations2010` follow the chapter/section references verified in the task brief and repository docstrings without fabricating unverified page numbers.

---

## 6. Verification Results

All checks ran cleanly on the final code (`git branch --show-current` = `work/PARABOLIC-SCHAUDER-CONSTANT-COEFFICIENTS`):

1. **Slotted build (`with-slot --light`):**
   ```bash
   python3 tools/mfg.py with-slot --light --purpose "build parabolic Schauder modules and check_axioms" -- lake build PDEBase.Parabolic.HeatPotentialsHessianHolder PDEBase.Parabolic.SchauderConstantCoefficients check_axioms
   ```
   Result: exited `0`, `Build completed successfully (9081 jobs).`, with zero errors and zero compiler warnings on both files (other than the project-wide `imports Mathlib` module-system notice).
2. **Axiom check (`with-slot --light`):**
   ```bash
   python3 tools/mfg.py with-slot --light --purpose "check axioms parabolic Schauder modules" -- lake exe check_axioms PDEBase.Parabolic.HeatPotentialsHessianHolder PDEBase.Parabolic.SchauderConstantCoefficients
   ```
   Result: exited `0`, `check_axioms: OK (1615 declarations)`.
3. **Line counts, 100-column limit, and static hygiene grep:**
   - `lean/PDEBase/Parabolic/HeatPotentialsHessianHolder.lean`: `1092` lines, `0` lines over `100` Python characters.
   - `lean/PDEBase/Parabolic/SchauderConstantCoefficients.lean`: `1495` lines, `0` lines over `100` Python characters.
   - Grep for `sorry`, `axiom`, `native_decide`, `maxHeartbeats`, `implemented_by`, `unsafe`, `extern`, `run_cmd`, `elab`, `macro`, `syntax`, `initialize`, `#eval`, `import Lean`: `0` hits (`hygiene_clean`).
4. **Proposal verbatim check:**
   - Verified with Python that all `10` public declarations from `HeatPotentialsHessianHolder.lean` and all `20` public declarations from `SchauderConstantCoefficients.lean` appear character-for-character verbatim in `docs/proposals/PARABOLIC-SCHAUDER-CONSTANT-COEFFICIENTS.md`.
5. **Pre-flight (`python3 tools/mfg.py preflight`):**
   - Exited `0`: `Pre-flight: no problems found.` (plus the 2 expected >1,000-line advisory warnings for `1092` and `1495` lines).
