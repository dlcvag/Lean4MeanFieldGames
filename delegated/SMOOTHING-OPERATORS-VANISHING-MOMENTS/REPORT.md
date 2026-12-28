# Report: `SMOOTHING-OPERATORS-VANISHING-MOMENTS`

Branch: `work/SMOOTHING-OPERATORS-VANISHING-MOMENTS`  
Proposal: `docs/proposals/SMOOTHING-OPERATORS-VANISHING-MOMENTS.md`

---

## 1. What Was Stated and Proved

All public declarations sit in `namespace AnalysisBase.Holder` with domain `EuclideanSpace ℝ (Fin n)` (with Lebesgue `volume`) and codomain `F` (`[NormedAddCommGroup F] [NormedSpace ℝ F]`, plus `[CompleteSpace F]` wherever Bochner integrals or continuous multilinear map spaces in `F` appear). Every theorem is classified as a **project lemma** under section 7 of `plan.md`, matching the signatures in `docs/proposals/SMOOTHING-OPERATORS-VANISHING-MOMENTS.md` character for character, with zero `sorry` and zero custom axioms.

### In `lean/AnalysisBase/Holder/SmoothingKernel.lean` (390 lines, imports `Mathlib` only)
- **D1 (`IsSmoothingKernel`)**: `structure IsSmoothingKernel {n : ℕ} (N : ℕ) (χ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop` requiring `ContDiff ℝ ∞ χ`, `HasCompactSupport χ`, `∫ x, χ x = 1`, and `∫ x, (∏ j : Fin n, x j ^ α j) * χ x = 0` for all `α : Fin n →₀ ℕ` with `1 ≤ α.degree ≤ N`.
- **Order monotonicity**: `IsSmoothingKernel.of_le` (`M ≤ N → IsSmoothingKernel N χ → IsSmoothingKernel M χ`).
- **1(a) Existence (`exists_isSmoothingKernel`)**: For every `n N : ℕ`, constructs `χ = ∑ i : Fin (N + 1), c i * ((v i)⁻¹ ^ n * φ ((v i)⁻¹ • ·))` from `φ = (ContDiffBump (0 : EuclideanSpace ℝ (Fin n))).normed volume`, nodes `v i = (i : ℝ) + 1`, and Lagrange interpolation weights `c i = (Lagrange.basis Finset.univ v i).eval 0`. Scaling via `Measure.integral_comp_smul_of_nonneg` and `Lagrange.eq_interpolate` on `Polynomial.X ^ d` reduces the integral and moment equations to `d = 0` (`1`) and `1 ≤ d ≤ N` (`0`).
- **1(b) Scaling (`IsSmoothingKernel.scale`, `integral_abs_scale`, `tsupport_scale_subset`)**: For `0 < θ`, `y ↦ θ ^ n * χ (θ • y)` preserves `IsSmoothingKernel N`, preserves `∫ |·|`, and maps closed support into `θ⁻¹ • tsupport χ`.
- **1(c) Sign change for `N ≥ 2` (`IsSmoothingKernel.exists_neg`)**: For `0 < n`, `2 ≤ N`, `IsSmoothingKernel N χ → ∃ x, χ x < 0` (using second moments `α = Finsupp.single i 2`, `EuclideanSpace.norm_sq_eq`, and `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`).
- **1(d) Nonnegative order-1 kernel (`exists_nonneg_isSmoothingKernel_one`)**: A centered `ContDiffBump.normed` satisfies `IsSmoothingKernel 1` (oddness under `x ↦ -x` and `ContDiffBump.normed_neg`) and is everywhere nonnegative (`ContDiffBump.nonneg_normed`).
- **Optional 4(a) Prescribed closed-ball support (`exists_isSmoothingKernel_tsupport_subset`)**: Combines `exists_isSmoothingKernel`, compactness of `tsupport χ₀`, and `tsupport_scale_subset` to support `χ` inside `Metric.closedBall 0 R` for any `0 < R`.

### In `lean/AnalysisBase/Holder/SmoothingOperator.lean` (1,394 lines)
- **D2 & 2(a) Operator and integral forms**: `smoothingOperator`, `smoothingOperator_eq_integral` (`MeasureTheory.convolution_def`), and `smoothingOperator_eq_integral_rescaled` (`0 < θ` change of variables via `Measure.integral_comp_smul_of_nonneg`).
- **2(b) Moments kill Taylor polynomials (`private lemma integral_smul_taylorPoly_eq`)**: Uses `taylorPoly_add_eq_sum_multiIndexDeriv` to show `∫ y, χ y • taylorPoly N u x (x + c • y) = u x` for `IsSmoothingKernel N χ` and `ContDiffAt ℝ N u x`.
- **2(c) Commutation with derivatives (`iteratedFDeriv_smoothingOperator`)**: Induction on `m ≤ k` using `hasFDerivAt_integral_of_dominated_of_fderiv_le` on the rescaled form.
- **2(d) Smoothness, derivative bounds, and bundled CLM**:
  - `contDiff_smoothingOperator` (`HasCompactSupport.contDiff_convolution_left`)
  - `norm_iteratedFDeriv_smoothingOperator_le` (derivatives transferred to `χ_θ` via `HasCompactSupport.hasFDerivAt_convolution_left`)
  - `memCkHolder_smoothingOperator` (`MemCkHolder.of_bounds` and `holderWith_iteratedFDeriv_of_lt`)
  - `smoothingCLM` and `@[simp] smoothingCLM_apply` (`LinearMap.mkContinuous`, `CkHolderSpace.norm_ofBounds_le`)
- **3(a) Uniform `C^{k,α}` bound (`norm_smoothingCLM_le`)**: `‖S_θ u‖_{k,α} ≤ (∫ x, |χ x|) * ‖u‖` for all `θ > 0` and `α ≤ 1`.
- **3(b) Regularity gain (`exists_norm_smoothingCLM_le_rpow`)**: `‖S_θ u‖_{j,β} ≤ C * θ ^ (b - a) * ‖u‖` for `a = k + α ≤ j + β = b`, `α, β ≤ 1`, `θ ≥ 1`:
  - `m ≤ k`: sup bound by `I₀ * ‖u‖`;
  - `k < m`: subtracts `D^k u(x)` using `∫ D^{m-k} χ_θ = 0` (`integral_iteratedFDeriv_eq_zero`) and scales via `integral_norm_iteratedFDeriv_mul_rpow_scale`;
  - top seminorm: uses `nnHolderNorm_iteratedFDeriv_le_rpow` when `k < j`, splits `dist x y` at `θ⁻¹` when `k = j` (`norm_image_sub_le_of_norm_fderiv_le` vs. `norm_smoothingOperator_sub_le_of_holder`), and uses mean value on `D^{j+1} S_θ` when `(j, β) = (k - 1, 1)`, `α = 0`.
- **3(c) High-order approximation (`exists_norm_sub_smoothingCLM_le_rpow`)**: `‖embedOfLe hkj hα hαβ u - S_θ u‖_{k,α} ≤ C * θ ^ (a - b) * ‖u‖` for `IsSmoothingKernel N χ`, `α, β ≤ 1`, `hkj : k ≤ j`, `hαβ : k = j → α ≤ β`, and `(j : ℝ) + β ≤ (k : ℝ) + N + 1`:
  - `m ≤ k`: `norm_iteratedFDeriv_sub_smoothingOperator_le` obtains `C * θ ^ (-min (b - m) (N + 1)) * ‖u‖` via `norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le` (when `N + 1 ≤ j - m` or `0 < j - m, β = 0`), direct `C^{0,β}` difference (when `m = j`), or `norm_sub_taylorPoly_le_of_holder` (when `0 < j - m ≤ N, 0 < β`);
  - top seminorm: `nnHolderNorm_iteratedFDeriv_le_rpow` when `k < j`, and splitting `dist x y` at `θ⁻¹` when `k = j`.
- **Optional 4(b) Translation and periodicity invariance**: `smoothingOperator_translate` and `smoothingOperator_periodic`.

---

## 2. Generalizations and Necessary Hypotheses

### Generalizations beyond the minimal prompt assumptions
- `integral_abs_scale` and `tsupport_scale_subset` require only arbitrary `χ : EuclideanSpace ℝ (Fin n) → ℝ` and `0 < θ`.
- `iteratedFDeriv_smoothingOperator` requires only `Integrable χ` and `0 < θ` (no compact support, smoothness, unit integral, or vanishing moments).
- `contDiff_smoothingOperator`, `norm_iteratedFDeriv_smoothingOperator_le`, `memCkHolder_smoothingOperator`, `smoothingCLM`, `norm_smoothingCLM_le` (3(a)), and `exists_norm_smoothingCLM_le_rpow` (3(b)) require only `ContDiff ℝ ∞ χ` and `HasCompactSupport χ`, with no `IsSmoothingKernel` (`∫ χ = 1` or vanishing-moment) hypotheses.
- `smoothingOperator_periodic` is stated for any period vector `a : EuclideanSpace ℝ (Fin n)`, which specializes directly to `ℤⁿ`-periodicity.

### Necessary hypotheses retained (and why)
- `0 < n` in `IsSmoothingKernel.exists_neg`: for `n = 0`, `EuclideanSpace ℝ (Fin 0)` has `volume univ = 1` and no multi-index `α : Fin 0 →₀ ℕ` has `1 ≤ α.degree`, so `χ = fun _ => 1` satisfies `IsSmoothingKernel N χ` nonnegatively for all `N`.
- `[CompleteSpace F]`: Bochner integrals in incomplete normed spaces default to `0`, which would make derivative commutation and error bounds vacuous.
- `α ≤ 1`, `β ≤ 1`: required for nontrivial `C^{k,α}` / `C^{j,β}` spaces (`HolderInterpolation.lean`, `CkSpace.lean`).
- `1 ≤ θ` in 3(b) and 3(c): required for monotonicity of `θ ^ (m - a) ≤ θ ^ (b - a)` (with `m ≤ j`) and `θ ^ (-min (b - m) (N + 1)) ≤ θ ^ (a - b)`.
- `(j : ℝ) + β ≤ (k : ℝ) + N + 1` in 3(c): verified to be tight — with `N` vanishing moments (`N + 1` Taylor remainder), decay at derivative level `m ≤ k` cannot exceed `θ ^ (-(N + 1))`, while covering `(j, β) = (k + N + 1, 0)` and giving first-order mollifier approximation at `N = 0`.
- Compactly supported smooth kernels (`ContDiff ℝ ∞ χ`, `HasCompactSupport χ`) rather than Schwartz kernels: matches Mathlib's compact-support convolution calculus and Nash–Moser applications.

---

## 3. Existing Results Reused (Mathlib, TauCeti, Library)

- **Mathlib:** `ContDiffBump.normed` (`contDiff_normed`, `hasCompactSupport_normed`, `integral_normed`, `nonneg_normed`, `normed_neg`), `Lagrange.basis` / `Lagrange.eq_interpolate`, `MeasureTheory.convolution_def`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasCompactSupport.convolutionExists_left`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `MeasureTheory.Measure.integral_comp_smul_of_nonneg` / `integral_comp_smul`, `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearEquiv.integral_comp_comm`, `Convex.norm_image_sub_le_of_norm_fderiv_le`.
- **Library (`lean/AnalysisBase/Holder/`):**
  - `CkSpace.lean`: `MemCkHolder`, `MemCkHolder.of_bounds`, `holderWith_iteratedFDeriv_of_lt`, `CkHolderSpace`, `CkHolderSpace.norm_def`, `iteratedFDerivBCF`, `norm_iteratedFDeriv_le`, `nnHolderNorm_iteratedFDeriv_le`, `norm_iteratedFDeriv_sub_le`, `ofBounds`, `norm_ofBounds_le`, `embedOfLe`. (`holderOnWith_of_dist_le` comes via `AnalysisBase.Interface.Holder` imported by `CkSpace.lean`.)
  - `HolderInterpolation.lean`: `nnHolderNorm_iteratedFDeriv_le_rpow`.
  - `TaylorJets.lean`: `taylorPoly`, `taylorPoly_add`, `norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le`, `norm_sub_taylorPoly_le_of_holder`.
  - `MultiIndexTaylor.lean`: `multiIndexDeriv`, `taylorPoly_add_eq_sum_multiIndexDeriv`.
- **TauCeti:** Checked `TauCeti.contDiff_convolution_left_of_dominated` / `iteratedFDeriv_convolution_*_of_dominated` and `HolderOnWith.of_dist_le` via `mfg.py search`. Per task rules, `TauCeti` was not imported directly (no interface file is in this task's allowlist) and no TauCeti proofs were copied.

---

## 4. What Is Left and Why

- **Optional item 4(c) (3(a)–(c) for Schwartz kernels `SchwartzMap`)**: Left out as optional. Mathlib's convolution differentiation API (`HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_left`) requires `HasCompactSupport`, and `TauCeti` cannot be imported directly in `AnalysisBase/Holder/` without an `Interface/` wrapper (not in the allowed files for this task).

---

## 5. New Definitions Requiring Owner Approval

1. `AnalysisBase.Holder.IsSmoothingKernel` (`structure` in `lean/AnalysisBase/Holder/SmoothingKernel.lean`)
2. `AnalysisBase.Holder.smoothingOperator` (`noncomputable def` in `lean/AnalysisBase/Holder/SmoothingOperator.lean`)
3. `AnalysisBase.Holder.smoothingCLM` (`noncomputable def` in `lean/AnalysisBase/Holder/SmoothingOperator.lean`)

---

## 6. Verification and Uncertainty

- **Exact checks run after final edits:**
  - `python3 tools/mfg.py fix --dry-run` -> `Nothing to fix.`
  - `python3 tools/mfg.py preflight` -> `Pre-flight: no problems found.` (non-failing length warning only: `SmoothingOperator.lean` is `1394` lines, below the `1500` limit; max column length `100` in both files).
  - `python3 tools/mfg.py with-slot --purpose "Rebuild SMOOTHING-OPERATORS-VANISHING-MOMENTS and check_axioms" -- sh -c 'lake build AnalysisBase.Holder.SmoothingKernel AnalysisBase.Holder.SmoothingOperator check_axioms && lake exe check_axioms AnalysisBase.Holder.SmoothingKernel AnalysisBase.Holder.SmoothingOperator'` -> exited `0`, `Build completed successfully (9066 jobs).`, zero errors, zero warnings beyond the standard `imports Mathlib` module-system notice, and `check_axioms: OK (778 declarations)`.
  - Python verification script: all `23` Lean signature blocks in `docs/proposals/SMOOTHING-OPERATORS-VANISHING-MOMENTS.md` appear verbatim byte-for-byte in `SmoothingKernel.lean` and `SmoothingOperator.lean`; zero occurrences of `sorry`, `axiom`, `TauCeti`, `native_decide`, `implemented_by`, `unsafe`, `extern`; `SmoothingKernel.lean` = `390` lines (max `100` cols), `SmoothingOperator.lean` = `1394` lines (max `100` cols).
- **What I am unsure of:**
  - `bibliography/proposed.bib` adds `@article{hormanderBoundaryProblemsPhysicalGeodesy1976, ...}` (cited in `docs/proposals/SMOOTHING-OPERATORS-VANISHING-MOMENTS.md` as background context); its metadata (`volume = {62}`, `number = {1}`, `pages = {1--52}`, `year = {1976}`) is **not verified** against a copy/PDF because none is in `literature/`. Every Lean result is accordingly classified in the proposal as a **project lemma**.
