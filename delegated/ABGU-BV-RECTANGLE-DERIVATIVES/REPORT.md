# Report: `ABGU-BV-RECTANGLE-DERIVATIVES`

Date: 19 November 2026. Branch: `work/ABGU-BV-RECTANGLE-DERIVATIVES`.

## 1. Summary of what was stated and proved

All four requested results (five public theorems, separating existence and uniqueness in item (1))
are proposed with exact signatures in `docs/proposals/ABGU-BV-RECTANGLE-DERIVATIVES.md` and proved
without `sorry`, new axioms, or metaprogramming in
`lean/AnalysisBase/BoundedVariation/RectangleDerivative.lean` (`namespace AnalysisBase.BoundedVariation`):

1. **`exists_rectangle_bv_derivatives`** (proposed note `BV-Rectangle-Derivatives-Existence`):
   For `f : ℝ × ℝ → ℝ` belonging to `MemBV` on an open rectangle `Ω = Ioo a b ×ˢ Ioo c d` via the
   coordinate equivalence `x ↦ (x 0, x 1)` with `E 2 = EuclideanSpace ℝ (Fin 2)`, produces finite
   signed measures `μ_t, μ_x : SignedMeasure (ℝ × ℝ)` vanishing on all measurable sets disjoint
   from `Ω`, with total variations bounded by `variation`, explicit integrability of
   `f * fderiv ℝ ζ · (1, 0)` and `f * fderiv ℝ ζ · (0, 1)` on `Ω` and of `ζ` against both Jordan
   parts `posPart` and `negPart`, and the integration-by-parts identities
   `∫_Ω f ζ_t = -(∫ ζ dμ_t⁺ - ∫ ζ dμ_t⁻)` and `∫_Ω f ζ_x = -(∫ ζ dμ_x⁺ - ∫ ζ dμ_x⁻)` for every
   `C¹` function `ζ` with compact support contained in `Ω`.
2. **`rectangle_bv_derivatives_unique`** (proposed note `BV-Rectangle-Derivatives-Unique`):
   Uniqueness of `(μ_t, μ_x)` among pairs of finite signed measures on `ℝ × ℝ` vanishing on
   measurable sets disjoint from `Ω` that satisfy the `C_c¹(Ω)` integration-by-parts identities
   for `f`.
3. **`rectangle_bv_derivatives_tendsto`** (proposed note `BV-Rectangle-Derivatives-Weak-Convergence`):
   If `f_k ∈ BV(Ω)` has uniformly bounded variations (`⨆ k, variation ... < ⊤`) and `f_k → f_lim`
   in `L¹(Ω)` (`Tendsto (fun k => eLpNorm (f k - f_lim) 1 (volume.restrict Ω)) atTop (𝓝 0)`), then
   `f_lim ∈ BV(Ω)` and for every continuous `ζ : ℝ × ℝ → ℝ` with compact support contained in `Ω`,
   the Jordan-part integrals of `ζ` against `μ_t^k` and `μ_x^k` converge to those against `ν_t`
   and `ν_x` (with explicit Jordan-part integrability).
4. **`rectangle_bv_deriv_x_add_density_nonneg_of_tendsto`** (proposed note
   `BV-Rectangle-Derivative-Limit-Nonneg`):
   If moreover `g ∈ L¹(Ω)` and `0 ≤ μ_x^k(A) + ∫_{A ∩ Ω} g` for every `k` and every measurable set
   `A ⊆ ℝ × ℝ`, then in the limit both setwise nonnegativity
   `0 ≤ ν_x(A) + ∫_{A ∩ Ω} g` for all measurable `A` and distributional nonnegativity
   `0 ≤ (∫ ζ dν_x⁺ - ∫ ζ dν_x⁻) + ∫_Ω ζ g` for all nonnegative `ζ ∈ C_c(Ω)` hold (with explicit
   integrability of all integrands).
5. **`rectangle_bv_derivatives_of_weakDeriv`** (proposed note `BV-Rectangle-Derivatives-W11`):
   If `f, f_t, f_x ∈ L¹(Ω)` satisfy the `W^{1,1}(Ω)` weak-derivative integration-by-parts
   identities against `C_c¹(Ω)`, then `f ∈ BV(Ω)` with
   `variation ≤ (∫⁻_Ω ‖f_t‖ₑ) + (∫⁻_Ω ‖f_x‖ₑ)`, the signed measures
   `μ_t₀ = (volume.restrict Ω).withDensityᵥ f_t` and
   `μ_x₀ = (volume.restrict Ω).withDensityᵥ f_x` evaluate on measurable sets `A` to
   `∫_{A ∩ Ω} f_t` and `∫_{A ∩ Ω} f_x` (vanishing when `Disjoint A Ω`), integrate continuous
   compactly supported functions `ζ` via their Jordan parts as `∫_Ω ζ f_t` and `∫_Ω ζ f_x`, and
   coincide with any signed derivative measures of `f` on `Ω`.

Keep three statuses distinct as `AGENTS.md` requires: all five theorems are **implemented** (compile
and pass kernel replay and `check_axioms`), **no challenge is checked yet** (no challenge or vault
note was written per `TASK.md`), and **nothing is reviewed yet**.

## 2. What Mathlib and the library already had

- **Mathlib:**
  - 1D bounded variation (`BoundedVariationOn` in `Mathlib/Analysis/BoundedVariation.lean` and
    Stieltjes vector measures in `Mathlib/MeasureTheory/VectorMeasure/BoundedVariation.lean`),
    which does not cover multivariable distributional `BV(Ω)`.
  - General vector- and signed-measure infrastructure (`SignedMeasure`, `toJordanDecomposition`,
    `totalVariation_eq_variation`, `Measure.withDensityᵥ`,
    `withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part`, `VectorMeasure.integral`,
    `VectorMeasure.integral_toSignedMeasure`, `VectorMeasure.integral_map_equiv`), smooth bump
    convolutions (`ContDiffBump.normed_convolution_eq_right`, `ContDiffBump.dist_normed_convolution_le`),
    smooth Urysohn cutoffs (`exists_contDiff_support_eq_eq_one_iff`), and volume-preserving
    coordinate bridges (`PiLp.volume_preserving_ofLp`, `volume_preserving_finTwoArrow`).
- **Lean4MFG library (`lean/AnalysisBase/BoundedVariation/`):**
  - `Spec/BoundedVariation/Basic.lean`: `E d := EuclideanSpace ℝ (Fin d)`, `variation`, `MemBV`,
    `HasBVGradient` (as `VectorMeasure (E d) (E d)`).
  - `DerivativeInterface.lean`: `memBV_iff_gradient`, `gradient_unique`, `gradient_unique_mass`,
    `HasBVGradient.coord_decomposition` on `E d` (used directly for item (1)).
  - `VariationDensity.lean`: `variation_lowerSemicontinuous` on `E d` (used directly in item (2)
    to deduce `MemBV` of `f_lim` automatically from `L¹(Ω)` convergence and uniformly bounded
    variations).
  - `BoxCompactness.lean`: `bv_box_compactness` on `E d` (`L¹` subsequence convergence and
    variation lower semicontinuity, without derivative-measure convergence).
  - `WeakApproximation.lean`: `strict_convergence_weak_derivatives` on `E d`, which requires
    **strict** BV convergence (`variation Ω (u k) → variation Ω v`) and tests on `C_c(E d)`. That
    does not cover item (2), where only `⨆ k, variation ... < ⊤` holds (weak* BV limits can lose
    total variation on the boundary or interior).

## 3. What is left out

Nothing from `TASK.md` was left out. General Radon weak* sequential compactness remains in its
separate open task `EG-RADON-WEAK-COMPACTNESS` and was intentionally not developed here, per
`TASK.md`. BV boundary traces and the rectangle Gauss–Green formula up to the boundary (needed later
for Theorem 3.5 and Lemma 3.8 of the paper) belong to separate tasks in the `ABGU-BV-RECT` layer.

## 4. New public definitions

**None.** Zero new public definitions or structures were introduced (all internal bridges such as
`planeCLE`, `planeMeasEquiv`, `jordanIntegral`, and `coordMeasure` are `private` to
`RectangleDerivative.lean`). Every public theorem signature uses only `Mathlib` and
`AnalysisBase.Spec.BoundedVariation.Basic` (`E`, `MemBV`, `variation`), so future challenges can
import `Mathlib` and `AnalysisBase.Spec.BoundedVariation.Basic` alone without touching `Spec/` or
`Interface/` and no new definition requires owner approval.

## 5. Places where the paper's argument needed more detail in formalization

1. **Support containment under mollification in weak* convergence (`main.tex`, Theorem 3.7,
   lines 928–941, and Appendix A, lines 1510–1535):** When approximating a continuous compactly
   supported test `ζ ∈ C_c(Ω)` uniformly by `C¹` functions `ψ` so that interior integration by
   parts applies without boundary terms, `tsupport ψ` must remain strictly inside the open
   rectangle `Ω`. In `exists_c1_compactSupport_subset_dist_le`, we extract a `δ`-thickening of
   `tsupport ζ` inside `Ω` (`IsCompact.exists_thickening_subset_open`) and convolve `ζ` with a
   normalized `ContDiffBump` of outer radius `r ≤ min r₀ (δ / 2)`, proving
   `Function.support ψ ⊆ Metric.thickening r (tsupport ζ)` via `ContDiffBump.normed_convolution_eq_right`
   and `tsupport ψ ⊆ Metric.thickening δ (tsupport ζ) ⊆ Ω` by the triangle inequality.
2. **Automatic uniform bound on `(μ_i^k).totalVariation univ` from `variation` (`main.tex`,
   Appendix A, line 1524):** When `μ_t^k` and `μ_x^k` are passed via their integration-by-parts
   characterization rather than constructed inline, their uniform total-variation bound is deduced
   by identifying them with the canonical coordinate projections of the Euclidean BV gradient via
   single-coordinate uniqueness (`signedMeasure_eq_of_ibp_coord`) and applying
   `exists_rectangle_bv_derivatives`.
3. **Equivalence between setwise `SignedMeasure` nonnegativity and `C_c(Ω)` test nonnegativity in
   Corollary 3.20 (`main.tex`, lines 1309–1312):** The paper passes from a.e. nonnegativity of
   `ψ^ε_x + φ^0_x` to Radon-measure nonnegativity of `D_x ψ + φ^0_x` in two sentences, while the
   paper's draft specification (`IsWeakSolution`) encodes measure nonnegativity setwise on all
   measurable sets `A : Set (ℝ × ℝ)`. Bridging setwise nonnegativity at step `k` to `C_c(Ω)`
   pairing nonnegativity uses the Hahn–Jordan null set to prove `(μ_x^k + g dz).negPart = 0`
   (`negPart_eq_zero_of_nonneg`), and recovering setwise nonnegativity in the limit from `C_c¹(Ω)`
   test nonnegativity (`nonneg_of_c1_test_nonneg`) uses outer regularity around compact subsets of
   `Ω`, smooth Urysohn cutoffs (`plane_compact_cutoff`), inner compact regularity on measurable
   subsets of `Ω`, and vanishing on `A \ Ω`.
4. **Automatic `MemBV` of the `L¹` limit (`main.tex`, Theorem 3.7, line 933):** Rather than
   requiring `MemBV` of `f_lim` as an extra hypothesis in item (2), `memBV_limit_of_l1_tendsto`
   deduces `IntegrableOn f_lim Ω` from `eLpNorm (f k₀ - f_lim) 1 (volume.restrict Ω) < 1 < ∞`
   (using the fact that Mathlib's `eLpNorm` is `∞` for non-`AEStronglyMeasurable` functions) and
   then deduces finite variation of `f_lim` from `variation_lowerSemicontinuous`.

## 6. Uncertainties and verification gates

- **Uncertainties:** None regarding mathematical validity or vacuity. All theorems hold for general
  `a, b, c, d : ℝ` (including degenerate/empty rectangles when `b ≤ a` or `d ≤ c`) and are
  non-vacuous on nondegenerate rectangles `a < b`, `c < d`. Item (3) is stated specifically for
  `μ_x` and `ν_x` to match `TASK.md` item (3) and Corollary 3.20 (`D_x ψ + φ^0_x ≥ 0`); the private
  machinery (`tendsto_coord_signedMeasure` and `nonneg_of_c1_test_nonneg`) is coordinate-agnostic
  if a temporal counterpart is ever needed.
- **Verification commands run:**
  - `lake build AnalysisBase.BoundedVariation.RectangleDerivative check_axioms` — passed (0 errors,
    0 linter warnings).
  - `lake exe check_axioms AnalysisBase.BoundedVariation.RectangleDerivative` — `check_axioms: OK
    (193 declarations)`.
  - `python3 tools/mfg.py check` — passed (`check_replay: OK (9868 declarations in 425 modules)`,
    `check_axioms: OK (9029 declarations)`, `coherence: 453 notes, 0 problems`).
