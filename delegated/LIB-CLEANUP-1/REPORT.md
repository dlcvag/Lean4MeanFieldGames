# LIB-CLEANUP-1 report

## Summary

Completed both clean-ups in `AnalysisBase.Monotone` and `Papers.FerreiraGomesUcer2025`, documented the signatures and declaration mapping in `docs/proposals/LIB-CLEANUP-1.md`, and verified all gates.

## Part A: Coercivity criteria (`lean/AnalysisBase/Monotone/CoerciveCriteria.lean` and `Pullback.lean`)

### What moved
1. **`isCoerciveOperator_of_product_power_lower_bound`** moved from `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/SimplePower/Regularized.lean` into the new library module `lean/AnalysisBase/Monotone/CoerciveCriteria.lean` (`namespace AnalysisBase.Monotone`) with its statement unchanged.
2. **`absorb_lower_power`**, previously duplicated identically as a `private theorem` in both `SimplePower/Regularized.lean` and `Congestion/Regularized.lean`, moved to `lean/AnalysisBase/Monotone/CoerciveCriteria.lean` (`namespace AnalysisBase.Monotone`). Both `SimplePower/Regularized.lean` and `Congestion/Regularized.lean` now import `AnalysisBase.Monotone.CoerciveCriteria` and use the library definitions (`Congestion/Regularized.lean` no longer reaches into `SimplePower.isCoerciveOperator_of_product_power_lower_bound`).
3. **`tendsto_rpow_sub_mul_sub_div_atTop`** (the private scalar superlinear limit lemma) moved from `lean/AnalysisBase/Monotone/Pullback.lean` to `lean/AnalysisBase/Monotone/CoerciveCriteria.lean` alongside the single-base-point criterion.

### What was weakened, and what was left compatible
- Added **`isCoerciveOperator_of_single_power_lower_bound`** in `lean/AnalysisBase/Monotone/CoerciveCriteria.lean`, weakening the radial lower-bound hypothesis from `∀ w ∈ K, ∃ C D R : ℝ, ...` (`K.Nonempty`) to a single base point `w₀ ∈ K` and fixed constants `C, D, R : ℝ`.
- Checked all uses of `isCoerciveOperator_of_power_lower_bound` across `lean/` and `examples/`:
  - `lean/AnalysisBase/Lp/DualityMap.lean:178`
  - `lean/AnalysisBase/Sobolev/TorusRegularizer.lean:157`
  - `lean/AnalysisBase/Sobolev/TorusRegularizer.lean:200`
  All three call sites are outside this task's allowed file list and apply `isCoerciveOperator_of_power_lower_bound hD hp` followed immediately by `intro g _`, expecting the `∀ w ∈ K, ∃ C D R, ...` shape. Changing `isCoerciveOperator_of_power_lower_bound` in place breaks those uneditable files. Per the packet rule ("If another file stops compiling because of your change, don't edit it: undo the change that broke it and report"), `Pullback.isCoerciveOperator_of_power_lower_bound` was kept with its exact signature and reduced to a 3-line wrapper delegating to `isCoerciveOperator_of_single_power_lower_bound` on `hne.choose`.

## Part B: `PowerMap.lean` vs. `GammaPower.lean`

### Proofs deriving from `AnalysisBase.Convex.GammaPower`
`lean/AnalysisBase/Monotone/PowerMap.lean` imports `AnalysisBase.Convex.GammaPower` and derives the three matching public results directly in one line each:
- `norm_powerMap` $\leftarrow$ `AnalysisBase.Convex.norm_norm_rpow_smul`
- `inner_powerMap_sub_nonneg` $\leftarrow$ `AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg`
- `continuous_powerMap` $\leftarrow$ `AnalysisBase.Convex.continuous_norm_rpow_smul`

In addition, `abs_inner_powerMap_le_young` was tightened to use `hpq.sub_one_mul_conj` for `(p - 1) * q = p`, matching `GammaPower.lean`, and the module docstring of `PowerMap.lean` now explicitly records the relationship to `GammaPower.lean`. Every `PowerMap` declaration name and statement is unchanged.

### Differences found and declarations left standalone
1. **`inner_powerMap_self` vs. `GammaPower.inner_norm_rpow_smul_self`:** `GammaPower.inner_norm_rpow_smul_self` is `private` in `GammaPower.lean`. Because `GammaPower.lean` may not be modified, `inner_powerMap_self` remains proved directly in `PowerMap.lean`.
2. **`inner_powerMap_sub_ge` vs. `GammaPower.inner_norm_rpow_smul_sub_lower_bound`:** `PowerMap.inner_powerMap_sub_ge` proves the sharp unshifted radial inequality
   `(‖v‖ ^ (p - 1) - ‖w‖ ^ (p - 1)) * (‖v‖ - ‖w‖) ≤ ⟪powerMap p v - powerMap p w, v - w⟫`
   (using `norm_powerMap`, which delegates to `GammaPower.norm_norm_rpow_smul`). By contrast, `GammaPower.inner_norm_rpow_smul_sub_lower_bound` absorbs cross terms via Young's inequality to obtain `∃ C ≥ 0, ∀ x y, (1 / 2) * ‖x‖ ^ γ - C * ‖y‖ ^ γ ≤ ...`, which is strictly weaker (for example at `w = 0, ‖v‖ = 1`, where `(1 / 2) < 1`). Therefore `inner_powerMap_sub_ge` cannot be derived from `inner_norm_rpow_smul_sub_lower_bound` and was left with its 4-line Cauchy–Schwarz + `norm_powerMap` proof.
3. **No counterpart in `GammaPower.lean`:** `powerMap` and `powerMap_zero` (defined on general `NormedSpace ℝ E` for arbitrary `p : ℝ`), strict monotonicity (`inner_powerMap_sub_eq_zero_iff`, `inner_powerMap_sub_pos`), the scalar `ℝ` specializations (`powerMap_real` through `continuous_rpow_sub_two_mul`), and the Cauchy–Schwarz / sharp conjugate Young bounds (`abs_inner_powerMap_le`, `abs_inner_powerMap_le_young`, `inner_powerMap_le_young`) have no counterpart in `GammaPower.lean` and stay in `PowerMap.lean`.

## Verification

1. `lake build` at repository root: passed (`9173` jobs).
2. `lake build` in `examples/FerreiraGomesUcer2025`: passed (`9115` jobs).
3. `python3 tools/mfg.py check` from repository root: passed (`check_replay: OK (4182 declarations in 152 modules)`, `check_axioms: OK (4182 declarations)`, `coherence: 310 notes, 0 problems`).
