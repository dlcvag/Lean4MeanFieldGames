# LP-YOUNG Report: Young's Convolution Inequality

## Verification Status

All required builds and checks pass on branch `work/LP-YOUNG`:

- `git branch --show-current` → `work/LP-YOUNG`
- `lake build AnalysisBase.Lp.Young` → succeeded (0 errors, 0 `mathlibStandardSet` linter warnings)
- `lake build Challenges.AnalysisBase.Lp.Young check_challenge check_axioms` → succeeded
- `lake exe check_challenge Challenges/AnalysisBase/Lp/Young.json` → `PASS AnalysisBase.Lp.young_convolution`
- `lake exe check_axioms AnalysisBase.Lp.Young` → `check_axioms: OK (12 declarations)` (`propext`, `Classical.choice`, `Quot.sound` only)
- Read-only verification of `mfg.source_problems`, `mfg.import_problems`, `mfg.structure_problems`, and `mfg.dependency_problems` → all `[]`

## Mathlib & Project Results Replacing Source Proofs

- **Reused from `AnalysisBase`:** `AnalysisBase.Lp.lintegral_Lp_lintegral_le` (imported from `AnalysisBase.Lp.MinkowskiIntegral`) for the $L^1 \times L^r \to L^r$ step.
- **Haar translation/reflection invariance (`lintegral_sub_right_eq_self`, `lintegral_sub_left_eq_self`):** Replaced the source's manual `MeasurePreserving` compositions and `measurePreserving_sub_left_euclidean` helper, without needing measurability side-goals on the shifted integrands.
- **Multi-factor convex-weight Hölder (`ENNReal.lintegral_prod_norm_pow_le` on `Fin 3`):** Replaced the source's 120-line two-stage conjugate-exponent proof of `lintegral_mul_three_le_prod_Lp` with an 18-line lemma (`lintegral_mul_three_pow_le`).
- **Unconditional `ℝ≥0∞` exponent addition (`ENNReal.rpow_add_of_nonneg`):** Eliminated all four `0`/`⊤` boundary case splits in `ennreal_conv_decomp` (reducing 63 lines to 19 lines).
- **`r = ∞` endpoint (`ConvolutionExists.of_memLp_memLp`, `MeasureTheory.enorm_convolution_le`, `ContinuousLinearMap.opENorm_lsmul_le`, `eLpNormEssSup_le_of_ae_enorm_bound`):** Handled all Hölder-conjugate pairs `p⁻¹ + q⁻¹ = 1` in `ℝ≥0∞` (including `(1, ∞)` and `(∞, 1)`) directly.
- **Measurability, measurable representatives, and a.e. integrability (`AEStronglyMeasurable.convolution`, `AEStronglyMeasurable.convolution_integrand_snd`, `AEStronglyMeasurable.enorm`, `AEMeasurable.mk`, `Measure.measurePreserving_sub_left`, `hasFiniteIntegral_iff_enorm`, `ae_lt_top`):** Connected Banach-space-valued `MemLp` inputs to the `[0, ∞]` kernel inequality and established `∀ᵐ x, ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) volume`.

## Line Counts and Mathlib `v4.35.0` Changes

- **Source (`delegated/LP-YOUNG/source/YoungConvolution.lean`):** 742 lines (proved only `[0, ∞]`-valued measurable functions with finite real exponents under `[NeZero d]`).
- **Ported & generalized (`lean/AnalysisBase/Lp/Young.lean`):** 362 lines (all lines ≤ 100 columns). Internally, `private theorem young_convolution_general` proves the full Banach-space-valued, `AEStronglyMeasurable`, `[1, ∞]`-exponent theorem on any abelian measurable group `(G, μ)` with `[SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]`, and `young_convolution` specializes it in one line to `EuclideanSpace ℝ (Fin d)` for all `d : ℕ` (including `d = 0`), establishing a.e. `ConvolutionExistsAt`, `MemLp`, and the `eLpNorm` inequality.
- **Changes / breakages relative to `LpSpaces` (`v4.29`) and `v4.35.0`:**
  - Dropped `import LpSpaces.LpOnSet` and `[NeZero d]`.
  - In Mathlib `v4.35.0`, `MemLp f r μ` is defined directly as `eLpNorm f r μ < ∞` (since `eLpNorm` evaluates to `∞` when `¬ AEStronglyMeasurable f μ`), rather than a conjunction `AEStronglyMeasurable f μ ∧ eLpNorm f r μ < ∞`.
  - `ENNReal.HolderConjugate p q` is a typeclass (`HolderTriple p q 1`), and `MeasureTheory.enorm_convolution_le` requires explicit `(p := p) (q := q)` when `p` and `q` do not appear in its `AEStronglyMeasurable` arguments.

## Observations

- Expressing the pointwise factorization directly with convex weights `1 / r`, `1 / p - 1 / r`, and `1 / q - 1 / r` on `f(y)^p * g(x - y)^q`, `f(y)^p`, and `g(x - y)^q` pairs directly with `ENNReal.lintegral_prod_norm_pow_le` and avoids all `p * r / (r - p)` fraction manipulation.
- Because `μ.measurePreserving_sub_left x` is measure-preserving for every `x` under `[μ.IsAddLeftInvariant] [μ.IsNegInvariant]`, replacing `‖f ·‖ₑ` and `‖g ·‖ₑ` by their measurable representatives `φ` and `ψ` preserves `∫⁻ y, ‖L (f y) (g (x - y))‖ₑ ∂μ = ∫⁻ y, φ y * ψ (x - y) ∂μ` at *every* `x`, making both the `eLpNorm` comparison and a.e. `HasFiniteIntegral` deduction immediate.
- Proving the result first for an arbitrary abelian measurable group `(G, μ)` (`young_convolution_general`) required zero extra lines of proof beyond typeclass binders (`AddCommGroup`, `MeasurableAdd₂`, `MeasurableNeg`, `SigmaFinite`, `IsAddLeftInvariant`, `IsNegInvariant`), since `[AddCommGroup G]` and `[μ.IsAddLeftInvariant]` synthesize `[μ.IsAddRightInvariant]` automatically.

## Unfinished Items

None. Everything required by the target statement is proved and checked.

## Addendum by Claude

The target was restated after this proof was committed, with the group form as the main theorem and the Euclidean form as a corollary. The proof already had exactly that group form as a private theorem, so this needed only a rename: `young_convolution_general` became `young_convolution`, and the old `young_convolution` became `young_convolution_euclidean`.
