# Report: `INTERVAL-WEAK-DERIVATIVE`

## Summary of Proved Results

All four target theorems from Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`), Section 8.2 (pp. 204–207) have been formalized and proved without `sorry` in `lean/AnalysisBase/Sobolev/IntervalWeakDerivative.lean`, with exact matching signatures proposed in `docs/proposals/INTERVAL-WEAK-DERIVATIVE.md`:

1. **`Interval-Weak-Derivative-Zero-Constant` (`AnalysisBase.Sobolev.interval_weak_derivative_zero_constant`, Brezis Lemma 8.1, p. 204):**
   For `a < b` and `f ∈ L^1_loc(a, b)` (`LocallyIntegrableOn f (Set.Ioo a b) volume`), if `∫ x in a..b, f x * deriv φ x = 0` for all `φ : ℝ → ℝ` with `ContDiff ℝ 1 φ`, `HasCompactSupport φ`, and `tsupport φ ⊆ Set.Ioo a b`, then there exists `c : ℝ` such that `f =ᵐ[volume.restrict (Set.Ioo a b)] fun _ => c`.
   - *Proof:* Fixing a smooth normalized bump `ρ` compactly supported in `(a, b)` with `∫_a^b ρ = 1` and setting `c = ∫_a^b f ρ`, every smooth test function `η` compactly supported in `(a, b)` decomposes as `η₀ + (∫_a^b η) ρ` where `η₀` has zero integral on `(a, b)` and therefore is the derivative of a `C_c^1(a, b)` test function `H(x) = ∫_a^x η₀(s) ds`. Applying the hypothesis to `H` shows `∫ η • (f - c) = 0` for all `η ∈ C_c^∞(a, b)`, and `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` concludes `f = c` almost everywhere on `(a, b)`.

2. **`Interval-Primitive-Weak-Derivative` (`AnalysisBase.Sobolev.interval_primitive_weak_derivative`, Brezis Lemma 8.2, p. 205):**
   For `a < b`, `y₀ ∈ (a, b)`, and `g ∈ L^1_loc(a, b)`, the primitive `v(x) = ∫_{y₀}^x g(t) dt` satisfies:
   - `∀ x ∈ Set.Ioo a b, IntervalIntegrable g volume y₀ x` (certifying non-vacuity of the interval integral at every point of `(a, b)`),
   - `ContinuousOn (fun x => ∫ t in y₀..x, g t) (Set.Ioo a b)`,
   - `LocallyIntegrableOn (fun x => ∫ t in y₀..x, g t) (Set.Ioo a b) volume`, and
   - `∫ x in a..b, (∫ t in y₀..x, g t) * deriv φ x = -∫ x in a..b, g x * φ x` for all `φ ∈ C_c^1(a, b)`.
   - *Proof:* On any compact subinterval `[a', b'] ⊂ (a, b)` containing `tsupport φ ∪ {y₀}`, `g` is interval-integrable and `v` is `AbsolutelyContinuousOnInterval v a' b'` with a.e. derivative `g`. Applying `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` on `[a', b']` and using `φ(a') = φ(b') = 0` gives the weak derivative identity.

3. **`Interval-Sobolev-Continuous-Representative` (`AnalysisBase.Sobolev.interval_sobolev_continuous_representative`, Brezis Theorem 8.2, p. 204):**
   For `a < b`, `1 ≤ p ≤ ∞`, and `(u, g) ∈ W^{1,p}(a, b)`, there exists `u_tilde : ℝ → ℝ` continuous on `[a, b]` (`ContinuousOn u_tilde (Set.Icc a b)`) such that `u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde` and `u_tilde x - u_tilde y = ∫ t in y..x, g t` for all `x, y ∈ [a, b]`; moreover, every `u_tilde` continuous on `[a, b]` agreeing a.e. with `u` on `(a, b)` satisfies this FTC formula on `[a, b]`.
   - *Proof:* Since `(a, b)` has finite measure and `1 ≤ p`, `u` and `g` are integrable on `(a, b)`, so `P(x) = ∫_a^x g(s) ds` is absolutely continuous on `[a, b]` and has weak derivative `g`. By Lemma 8.1 (`interval_weak_derivative_zero_constant`), `u - P` is a.e. equal to a constant `c`, giving `U = c + P ∈ C([a, b])`. Any other continuous representative on `[a, b]` agreeing a.e. with `u` on `(a, b)` coincides with `U` on `(a, b)` by `Measure.eqOn_Ioo_of_ae_eq` and on `[a, b]` by density of `(a, b)` in `[a, b]`.

4. **`Interval-W1-Infty-Iff-Lipschitz` (`AnalysisBase.Sobolev.interval_w1_infty_iff_lipschitz`, Brezis Proposition 8.4, p. 207):**
   For `a < b` and `u ∈ L^∞(a, b)`, `u ∈ W^{1,∞}(a, b)` if and only if there exists `C ≥ 0` such that `∀ᵐ x ∂volume.restrict (Set.Ioo a b), ∀ᵐ y ∂volume.restrict (Set.Ioo a b), ‖u x - u y‖ ≤ C * |x - y|`.
   - *Proof:* In the forward direction, the continuous representative `u_tilde` from Theorem 8.2 satisfies `‖u_tilde x - u_tilde y‖ = ‖∫_y^x g(t) dt‖ ≤ ‖g‖_{L^∞(a, b)} |x - y|` via `ae_le_lpNorm_exponent_top` and `intervalIntegral.norm_integral_le_of_norm_le_const_ae`. In the converse direction, using a countable dense subset (`TopologicalSpace.exists_countable_dense`) of the full-measure set of `x ∈ (a, b)` where the a.e. Lipschitz bound holds, we upgrade the iterated `∀ᵐ x, ∀ᵐ y` bound to a pointwise `LipschitzOnWith` bound on a single full-measure subset `T ⊆ (a, b)`, extend `u|_T` to a globally `C`-Lipschitz function `U : ℝ → ℝ` via `LipschitzOnWith.extend_real`, and apply Mathlib's Rademacher integration-by-parts theorem (`LipschitzWith.memLp_lineDeriv` and `LipschitzWith.integral_lineDeriv_mul_eq`) to obtain the weak derivative `g(x) = lineDeriv ℝ U x 1 ∈ L^∞(a, b)`.

## Subtleties and Design Notes

1. **Continuous Representative and FTC up to the Boundary `[a, b]`:**
   While Lemma 8.2 works for `g ∈ L^1_loc(a, b)` and gives continuity on the open interval `(a, b)`, for `u ∈ W^{1,p}(a, b)` with `1 ≤ p ≤ ∞` on a bounded interval `(a, b)`, `g ∈ L^p(a, b) ⊆ L^1(a, b)` is integrable up to the endpoints `a` and `b`. Stating Theorem 8.2 with `ContinuousOn u_tilde (Set.Icc a b)` and the FTC identity for all `x, y ∈ Set.Icc a b` (together with the universal clause for any continuous representative on `Set.Icc a b`) allows downstream Chapter 8 batches (Sobolev calculus, embeddings, and Dirichlet boundary conditions) to evaluate `u_tilde a` and `u_tilde b` directly.
2. **Direct `C_c^1` Test-Function Formulation vs. Mathlib's `TestFunction` / `Distribution` API:**
   Mathlib's `TestFunction` (`𝓓^{n}(Ω, ℝ)`) and `Distribution` (`𝓓'^{n}(Ω, F)`) in `Mathlib/Analysis/Distribution/` carry bundled topological vector space structures (inductive limits of compact-convergence topologies over `Opens E`) designed for general vector-valued Schwartz distributions, and their module docstring explicitly notes that the theory currently contains very few mathematical statements. Using the direct predicate `∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b → ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x` avoids coercion boilerplate between `Opens ℝ` and `Set.Ioo a b`, interfaces directly with `intervalIntegral` and `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, and still connects cleanly to `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.

## Verification

- `lake build AnalysisBase.Sobolev.IntervalWeakDerivative check_axioms` succeeded.
- `lake exe check_axioms AnalysisBase.Sobolev.IntervalWeakDerivative` passed (`OK (24 declarations)`).
- `python3 tools/mfg.py check` passed.
