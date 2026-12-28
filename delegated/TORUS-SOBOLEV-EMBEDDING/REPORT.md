# Report: `TORUS-SOBOLEV-EMBEDDING`

## Summary of what was stated and proved

All requested results in `TASK.md` were stated, documented in `docs/proposals/TORUS-SOBOLEV-EMBEDDING.md`, and proved without `sorry` or new axioms:

1. **`lean/AnalysisBase/Lp/IntermediateConvergence.lean` (`namespace AnalysisBase.Lp`, 124 lines):**
   - `tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le` (`Lp-Intermediate-Convergence-Sub`): on any measure space `(α, μ)` and for any `NormedAddCommGroup E`, if `1 ≤ p ≤ q < r ≤ ∞`, `C ≠ ⊤`, `eLpNorm (f n - g) p μ → 0`, and `∀ n, eLpNorm (f n - g) r μ ≤ C`, then `eLpNorm (f n - g) q μ → 0`. Handles both finite `r` and `r = ⊤` as well as `p = q`, with no explicit measurability hypothesis needed because `eLpNorm h r μ ≤ C < ⊤` implies `AEStronglyMeasurable h μ`.
   - `tendsto_eLpNorm_of_tendsto_eLpNorm_of_le` (`Lp-Intermediate-Convergence`): application form assuming `∀ n, eLpNorm (f n) r μ ≤ C` and `eLpNorm g r μ ≤ C`, deduced from the difference-bound form via `eLpNorm_sub_le`.

2. **`lean/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean` (`namespace AnalysisBase.Sobolev`, 765 lines):**
   - **Exponent monotonicity on `𝕋ᵈ`:** continuous linear inclusion `monoExponent : Torus.W1p d p →L[ℝ] Torus.W1p d q` for `1 ≤ q ≤ p ≤ ∞`, together with `norm_monoExponent_le` (`‖monoExponent hqp u‖ ≤ ‖u‖`), `value_monoExponent`, `gradient_monoExponent`, and the pure-`Spec` theorem `torus_sobolev_mono_exponent` (`Torus-Sobolev-Exponent-Monotonicity`).
   - **Subcritical Sobolev embedding:** `torus_sobolev_embedding_subcritical` (`Torus-Sobolev-Embedding-Subcritical`) for `1 ≤ p < d` and `p* = d * p / (d - p)`, and `torus_sobolev_embedding_subcritical_le` (`Torus-Sobolev-Embedding-Subcritical-Le`) for every `1 ≤ r ≤ d * p / (d - p)`. Proved by multiplying smooth `ℤᵈ`-periodic functions by a fixed `ContDiffBump` cutoff equal to `1` on `closedBall 0 (d + 1) ⊇ (0, 1]^d` and supported in `closedBall 0 (d + 2)`, covering `closedBall 0 (d + 2)` by finitely many integer-lattice translates of `[0, 1)^d`, applying `gagliardo_nirenberg_sobolev_c1`, and extending from `SmoothPeriodic d` to `Torus.W1p d p` by `TorusDensity.smoothApproximation_tendsto` and completeness of `Lp ℝ p* (torusMeasure d)` (`memLp_and_eLpNorm_le_of_smooth_bound`).
   - **Critical and supercritical Sobolev embedding:** `torus_sobolev_embedding_ge_dim` (`Torus-Sobolev-Embedding-Critical-Supercritical`) for `2 ≤ d`, `(d : ℝ≥0∞) ≤ p` (covering all finite `p ≥ d` as well as `p = ⊤`), and every finite `r ≥ 1`, proved by lowering the exponent via `monoExponent` to `q = ENNReal.ofReal (d * s / (d + s)) ∈ [1, d)` where `s = max r.toReal (d + 1)` has `q* = s ≥ r`.
   - **One-dimensional Sobolev embedding:** `torus_sobolev_embedding_dim_one` (`Torus-Sobolev-Embedding-One-Dimensional`) for `d = 1` and `1 ≤ p ≤ ∞`, proving `MemLp (Torus.value u) ⊤ (torusMeasure 1)` and `eLpNorm (Torus.value u) ⊤ (torusMeasure 1) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖` (with `C = 2`), via `TorusPoincare.norm_sub_mean_le_integral_norm_deriv` on `SmoothPeriodic 1`, density extension to `Torus.W1p 1 1`, and `monoExponent` from `p` to `1`.

## What Mathlib and `AnalysisBase` already had

- **Mathlib:** `eLpNorm_le_eLpNorm_of_exponent_le` and `MemLp.mono_exponent` on probability spaces; `ContDiffBump` on `EuclideanSpace ℝ (Fin d)`; `cauchySeq_tendsto_of_complete` for `Lp`. Mathlib has log-convexity/Riesz–Thorin interpolation (`eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnreal`), while `AnalysisBase.Lp.Lyapunov` already wraps the `ℝ≥0∞` form cleanly as `eLpNorm_lyapunov` (including `p₁ = ⊤`), which `IntermediateConvergence.lean` reuses directly. Neither Mathlib nor `AnalysisBase.Lp` previously had the sequential `Tendsto` corollary for intermediate `L^q` norms.
- **`AnalysisBase`:** `gagliardo_nirenberg_sobolev_c1` (`SobolevInequalitiesC1.lean`, covering all `1 ≤ p < d` including `p = 1`), `TorusDensity.smoothApproximation_tendsto`, `quotient_eLpNorm` and `cellIco_eq_Ioc` (`TorusModel.lean`), and `TorusPoincare.norm_sub_mean_le_integral_norm_deriv`. No exponent-monotonicity map for `Torus.W1p` existed yet in `AnalysisBase.Sobolev`, so `monoExponent` and `torus_sobolev_mono_exponent` were proved in Section 1 of `TorusSobolevEmbedding.lean`.

## What was intentionally left out

- **Subcritical Rellich compactness into `L^q(𝕋ᵈ)` for `q < p*`:** as instructed in `TASK.md`, the compactness statement combining intermediate-`L^q` interpolation with Rellich–Kondrachov is left for the separate `TORUS-RELLICH` task.
- **Challenges and vault notes:** omitted per `TASK.md`; all 7 exact signatures and proposed note names are recorded in `docs/proposals/TORUS-SOBOLEV-EMBEDDING.md`.

## Design notes and checks

- **Non-vacuity of `d * p / (d - p)` in `ℝ≥0∞`:** verified in `one_le_p_star` (and documented in `docs/proposals/TORUS-SOBOLEV-EMBEDDING.md`) that for `1 ≤ p` and `p < d`, `p = (p₀ : ℝ≥0∞)` with `p₀ : ℝ≥0` satisfying `1 ≤ p₀ < d`, so `(d : ℝ≥0) - p₀ > 0` and `(d : ℝ≥0∞) * p / ((d : ℝ≥0∞) - p)` equals the genuine coercion `(((d : ℝ≥0) * p₀ / ((d : ℝ≥0) - p₀) : ℝ≥0) : ℝ≥0∞) ≥ 1`.
- **Unused-hypothesis cleanliness:** under `weak.linter.mathlibStandardSet = true`, `torus_sobolev_embedding_subcritical` omits explicit `(hd : 2 ≤ d)` and `(hp_top : p ≠ ⊤)` because `[Fact (1 ≤ p)]` and `(hpd : p < d)` already entail both (matching `gagliardo_nirenberg_sobolev_c1`). In `torus_sobolev_embedding_ge_dim`, omitting `p ≠ ⊤` makes the theorem strictly stronger (covering `p = ⊤` as well as every finite `p ≥ d`).
