# LP-LYAPUNOV Report: Lyapunov's Interpolation Inequality

## Verification Status

All required builds and checks pass on branch `work/LP-LYAPUNOV`:

- `git branch --show-current` → `work/LP-LYAPUNOV`
- `lake build AnalysisBase.Lp.Lyapunov` → succeeded (0 errors, 0 `mathlibStandardSet` linter warnings)
- `lake build Challenges.AnalysisBase.Lp.Lyapunov check_challenge check_axioms` → succeeded
- `lake exe check_challenge Challenges/AnalysisBase/Lp/Lyapunov.json` → `PASS AnalysisBase.Lp.eLpNorm_lyapunov`
- `lake exe check_axioms AnalysisBase.Lp.Lyapunov` → `check_axioms: OK (1 declarations)` (`propext`, `Classical.choice`, `Quot.sound` only)
- Read-only verification of `mfg.source_problems`, `mfg.import_problems`, `mfg.structure_problems`, and `mfg.dependency_problems` → all `[]`

## Mathlib Results Replacing Source Proofs

Instead of porting the source's finite-exponent `lintegral` proof (`ENNReal.lintegral_mul_norm_pow_le`) and adding separate `L^∞` endpoint proofs, the entire `[0, ∞]` theorem for all `p₀, p₁, p_θ ∈ (0, ∞]` was proved uniformly at the `eLpNorm` level using:

- **`ENNReal.HolderTriple` & `MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal`:** Hölder's inequality directly for `eLpNorm` on `ℝ≥0∞`-valued functions across all `p, q, r : ℝ≥0∞` satisfying `p⁻¹ + q⁻¹ = r⁻¹` (including `0 < r < 1` and `∞` in any slot).
- **`MeasureTheory.eLpNorm_enorm_rpow`:** `eLpNorm (‖f ·‖ₑ ^ q) p μ = eLpNorm f (p * ENNReal.ofReal q) μ ^ q` for `0 < q` and *all* `p : ℝ≥0∞` (including `p = ∞`), eliminating any separate `eLpNormEssSup` argument when `p₀ = ∞` or `p₁ = ∞`.
- **`MeasureTheory.eLpNorm_enorm` & `ENNReal.rpow_add_of_nonneg`:** Rewrote `eLpNorm f p_θ μ` as `eLpNorm ((‖f ·‖ₑ ^ (1 - θ)) * (‖f ·‖ₑ ^ θ)) p_θ μ` unconditionally on `[0, ∞]` (handling `‖f x‖ₑ = 0` and `‖f x‖ₑ = ∞` without case splits).
- **`ENNReal.inv_div` & `ENNReal.div_mul_cancel`:** Handled the `ℝ≥0∞` exponent algebra `(p₀ / c₀)⁻¹ = c₀ * p₀⁻¹` and `(p₀ / c₀) * c₀ = p₀` uniformly for finite and infinite `p₀, p₁` once `0 < θ < 1`.

## Line Counts and Mathlib `v4.35.0` Changes

- **Source (`delegated/LP-LYAPUNOV/source/LpInterpolation.lean`):** 272 lines (finite exponents `0 < p₀, p₁, p_θ < ∞` only, plus `LpSpaces`-specific `eLpNormOn` / `eLpNormGlobal` / `MemLp` wrappers).
- **Ported & generalized (`lean/AnalysisBase/Lp/Lyapunov.lean`):** 73 lines (all lines ≤ 100 columns), proving `AnalysisBase.Lp.eLpNorm_lyapunov` for all nonzero exponents in `(0, ∞]`, including `∞` in any combination of `(p₀, p₁, p_θ)`.
- **What broke in the source against Mathlib `v4.35.0`:**
  - `import LpSpaces.LpGlobal`, `eLpNormOn`, `MemLpOn`, `eLpNormGlobal`, and `MemLpGlobal` were external to Mathlib and dropped per task rules.
  - `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal` now takes `(hf : AEStronglyMeasurable f μ)` because `eLpNorm f p μ` evaluates to `∞` when `¬ AEStronglyMeasurable f μ`.
  - `MeasureTheory.MemLp f p μ` is now defined directly as `eLpNorm f p μ < ∞` rather than a two-field `And` (`hf.1` / `hf.2` in the source's `MemLp.interp` no longer typecheck).

## Observations

- Splitting off the two trivial endpoints `θ = 0` and `θ = 1` first (3 lines each) guarantees `0 < 1 - θ` and `0 < θ`, so `c₀ = ENNReal.ofReal (1 - θ)` and `c₁ = ENNReal.ofReal θ` are strictly in `(0, ∞)`. Because `∞ / c = ∞` in `ℝ≥0∞` for `c ≠ ∞`, the scaled exponents `(p₀ / c₀, p₁ / c₁, p_θ)` form an `ENNReal.HolderTriple` whether `p₀` and `p₁` are finite or `∞`—so **no case split on finite vs. infinite exponents is needed anywhere in the proof**.
- Because `p` and `q` do not appear in the `AEStronglyMeasurable` hypotheses of `eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal`, passing `(p := p₀ / c₀) (q := p₁ / c₁)` explicitly avoids metavariables during `HolderTriple` typeclass synthesis.

## Unfinished Items

None. Everything required by the target statement is proved and checked.
