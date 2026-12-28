# Report: P-INFINITY-COMPANIONS

## What Was Proved

1. **`lean/AnalysisBase/Lp/MinkowskiIntegralTop.lean`** (`AnalysisBase.Lp.eLpNorm_lintegral_le`):
   - Proved the unified `eLpNorm` form of Minkowski's integral inequality for all `1 ≤ p ≤ ∞` (`{p : ℝ≥0∞} (hp : 1 ≤ p)`) and jointly measurable `F : α → β → ℝ≥0∞` on `σ`-finite measure spaces `(α, μ)` and `(β, ν)`:
     ```lean
     theorem eLpNorm_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
         {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
         {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
         eLpNorm (fun x => ∫⁻ y, F x y ∂ν) p μ ≤
           ∫⁻ y, eLpNorm (fun x => F x y) p μ ∂ν
     ```
   - Supporting private lemmas:
     - `measurable_essSup_prod_right`: measurability of the marginal essential supremum `y ↦ essSup (fun x => F x y) μ` on an `SFinite` space `μ`, proved via `measurable_of_Iic` and `measurable_measure_prodMk_right` by characterizing `{y | essSup (fun x => F x y) μ ≤ c}` as `{y | μ {x | c < F x y} = 0}`.
     - `essSup_lintegral_le`: the `p = ∞` (`essSup`) Minkowski integral inequality on `SFinite` spaces `μ` and `ν`, proved by applying Tonelli's theorem (`Measure.prod_apply_symm` and `Measure.ae_ae_of_ae_prod`) to the jointly measurable null set `{(x, y) | essSup (F · y) μ < F x y}`.
2. **`lean/AnalysisBase/Lp/NemytskiiTop.lean`** (`AnalysisBase.Lp.memLp_top_nemytskii`):
   - Proved the `r = s = ∞` Nemytskii mapping theorem for Carathéodory integrands `H : α → E → ℝ` with linear growth `|H x v| ≤ a x + C * ‖v‖` (`a ∈ L^∞(μ)`), combining `aestronglyMeasurable_nemytskii` from `AnalysisBase.Lp.Nemytskii` with `MemLp.mono'`.
3. **`docs/proposals/P-INFINITY-COMPANIONS.md`**:
   - Wrote ready-to-paste challenge files (`Challenges/AnalysisBase/Lp/MinkowskiIntegralTop.lean` and `Challenges/AnalysisBase/Lp/NemytskiiTop.lean`) and vault notes (`vault/AnalysisBase/Lp/Minkowski-Integral-Inequality-ELpNorm.md` and `vault/AnalysisBase/Lp/Nemytskii-Linfty.md`, without generated sections), citing only keys in `bibliography/` (`Ekeland`).
4. **Verification**:
   - Compiled `AnalysisBase.Lp.NemytskiiTop` and `AnalysisBase.Lp.MinkowskiIntegralTop` individually with `LEAN_NUM_THREADS=4`.
   - Verified `check_axioms` and `check_replay` on both new modules and their dependencies (`MinkowskiIntegral`, `Nemytskii`), and confirmed all lines are within 100 columns.

## Uncertainties

- None. Both proofs compile cleanly without warnings or custom axioms.

## Surprises

1. **Direct `eLpNorm` on `ℝ≥0∞`-valued functions without `.toReal` or `hF_top`:** In `docs/proposals/P-INFINITY-SWEEP.md`, the proposed signature of `eLpNorm_lintegral_le` wrapped `F x y` and `∫⁻ y, F x y ∂ν` in `.toReal` and added an extra hypothesis `(hF_top : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F x y ≠ ⊤)`. However, Mathlib already provides `instance : ENorm ℝ≥0∞` with `‖z‖ₑ = z` (`enorm_eq_self`) and `ENormedAddCommMonoid ℝ≥0∞`. Stating `eLpNorm_lintegral_le` directly for `F : α → β → ℝ≥0∞` drops both `.toReal` (which would artificially collapse `∫⁻ y, F x y ∂ν = ⊤` to `0`) and `hF_top`, giving a strictly more general and cleaner statement that matches the hypotheses of `lintegral_Lp_lintegral_le` verbatim while extending `p` from `ℝ` to `ℝ≥0∞` (`1 ≤ p ≤ ∞`).
2. **Rational-free measurability of the marginal essential supremum:** Instead of approximating the essential supremum through countable rational thresholds, `measurable_of_Iic` reduces measurability of `y ↦ essSup (fun x => F x y) μ` directly to the identity `{y | essSup (fun x => F x y) μ ≤ c} = {y | μ {x | c < F x y} = 0}` for each `c : ℝ≥0∞`, which is measurable in one step by `measurable_measure_prodMk_right`.
