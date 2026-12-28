/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: derivative measures of a BV function on a rectangle

Targets from `AnalysisBase.BoundedVariation.RectangleDerivative`: existence, uniqueness,
weak convergence and `W^{1,1}` identification of the signed derivative measures of a function of
bounded variation on an open rectangle `(a, b) × (c, d)`, used in Almadeh, Bakaryan, Gomes and
Üçer, *Ranking Mean-Field Planning Games* (`almadehRankingMeanFieldPlanning2026`). Each statement
is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- **Existence and variation bound of BV derivative measures on a rectangle** (Definition 3.4,
`BV_functions`, `main.tex` lines 901–909 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field
Planning Games*): for `f` in `MemBV` on an open rectangle `Ω = Ioo a b ×ˢ Ioo c d` (via the
coordinate equivalence `x ↦ (x 0, x 1)` with `EuclideanSpace ℝ (Fin 2)`), there exist finite signed
measures `μ_t, μ_x` on `ℝ × ℝ` vanishing on measurable sets disjoint from `Ω`, bounded in total
variation by `variation`, and satisfying integration by parts against `C¹` functions with compact
support in `Ω` via their Jordan parts. Where the paper tests against `C_c^∞(Ω)` and writes Radon
measures on `Ω`, testing against `C_c^1(Ω)` and extending finite signed measures by zero outside
`Ω` are equivalent by smooth mollification and restriction to `Ω`. -/
theorem exists_rectangle_bv_derivatives {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1))) :
    ∃ μ_t μ_x : SignedMeasure (ℝ × ℝ),
      (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0) ∧
      (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0) ∧
      μ_t.totalVariation univ ≤
        variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
          (fun x => f (x 0, x 1)) ∧
      μ_x.totalVariation univ ≤
        variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
          (fun x => f (x 0, x 1)) ∧
      ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) (Ioo a b ×ˢ Ioo c d) volume ∧
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) (Ioo a b ×ˢ Ioo c d) volume ∧
        Integrable ζ μ_t.toJordanDecomposition.posPart ∧
        Integrable ζ μ_t.toJordanDecomposition.negPart ∧
        Integrable ζ μ_x.toJordanDecomposition.posPart ∧
        Integrable ζ μ_x.toJordanDecomposition.negPart ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) := by
  sorry

/-- **Uniqueness of BV derivative measures on a rectangle** (Definition 3.4, `BV_functions`,
`main.tex` lines 901–909 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games*): two pairs of finite signed measures on `ℝ × ℝ` that vanish on measurable sets disjoint
from `Ω = Ioo a b ×ˢ Ioo c d` and satisfy the `C_c^1(Ω)` integration-by-parts identities for `f`
must coincide. -/
theorem rectangle_bv_derivatives_unique {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    {μ_t μ_x μ_t' μ_x' : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hμ_t'_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t' A = 0)
    (hμ_x'_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x' A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart))
    (hμ'_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t'.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t'.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x'.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x'.toJordanDecomposition.negPart)) :
    μ_t = μ_t' ∧ μ_x = μ_x' := by
  sorry

/-- **Weak* convergence of BV derivative measures on a rectangle against `C_c(Ω)`** (Theorem 3.7,
`compactness`, `main.tex` lines 928–941; Corollary 3.20, `cor:compactness`, lines 1305–1312; and
Appendix A, `app:bv-limit`, lines 1502–1536 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking
Mean-Field Planning Games*): if `f_k → f_lim` in `L¹(Ω)` on `Ω = Ioo a b ×ˢ Ioo c d` with
uniformly bounded BV variations, then `f_lim` belongs to `MemBV`, and the coordinate derivative
measures `(μ_t^k, μ_x^k)` converge to `(ν_t, ν_x)` against every continuous test function `ζ`
with compact support contained in `Ω`. Following Appendix A, convergence is proved first for
`C_c^1(Ω)` tests by integration by parts, and extended to `C_c(Ω)` by uniform mollification inside
`Ω` and the uniform bound on total variations, without invoking general Radon compactness. -/
theorem rectangle_bv_derivatives_tendsto {a b c d : ℝ}
    {f : ℕ → ℝ × ℝ → ℝ} {f_lim : ℝ × ℝ → ℝ}
    {μ_t μ_x : ℕ → SignedMeasure (ℝ × ℝ)} {ν_t ν_x : SignedMeasure (ℝ × ℝ)}
    (hf : ∀ k, MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1)))
    (hvar : (⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1))) < ⊤)
    (hL1 : Tendsto (fun k => eLpNorm (f k - f_lim) 1
      (volume.restrict (Ioo a b ×ˢ Ioo c d))) atTop (𝓝 0))
    (hμ_t_disj : ∀ k A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t k A = 0)
    (hμ_x_disj : ∀ k A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x k A = 0)
    (hμ_ibp : ∀ k (ζ : ℝ × ℝ → ℝ), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f k z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂(μ_t k).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(μ_t k).toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f k z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂(μ_x k).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(μ_x k).toJordanDecomposition.negPart))
    (hν_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → ν_t A = 0)
    (hν_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → ν_x A = 0)
    (hν_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f_lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂ν_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂ν_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f_lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart))
    {ζ : ℝ × ℝ → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d) :
    MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f_lim (x 0, x 1)) ∧
    (∀ k, Integrable ζ (μ_t k).toJordanDecomposition.posPart ∧
      Integrable ζ (μ_t k).toJordanDecomposition.negPart ∧
      Integrable ζ (μ_x k).toJordanDecomposition.posPart ∧
      Integrable ζ (μ_x k).toJordanDecomposition.negPart) ∧
    Integrable ζ ν_t.toJordanDecomposition.posPart ∧
    Integrable ζ ν_t.toJordanDecomposition.negPart ∧
    Integrable ζ ν_x.toJordanDecomposition.posPart ∧
    Integrable ζ ν_x.toJordanDecomposition.negPart ∧
    Tendsto (fun k => (∫ z, ζ z ∂(μ_t k).toJordanDecomposition.posPart) -
      ∫ z, ζ z ∂(μ_t k).toJordanDecomposition.negPart) atTop
      (𝓝 ((∫ z, ζ z ∂ν_t.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂ν_t.toJordanDecomposition.negPart)) ∧
    Tendsto (fun k => (∫ z, ζ z ∂(μ_x k).toJordanDecomposition.posPart) -
      ∫ z, ζ z ∂(μ_x k).toJordanDecomposition.negPart) atTop
      (𝓝 ((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart)) := by
  sorry

/-- **Passage to the limit of signed-measure nonnegativity on a rectangle** (Corollary 3.20,
`cor:compactness`, `main.tex` lines 1305–1312, specifically lines 1309–1312 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*): if `f_k → f_lim` in `L¹(Ω)` on
`Ω = Ioo a b ×ˢ Ioo c d` with uniformly bounded BV variations, `g ∈ L¹(Ω)`, and the spatial
derivative measures satisfy `μ_x^k(A) + ∫_{A ∩ Ω} g ≥ 0` for every `k` and every measurable set
`A`, then the limit spatial derivative measure `ν_x` satisfies `ν_x(A) + ∫_{A ∩ Ω} g ≥ 0` for
every measurable set `A` as well as nonnegativity against every nonnegative `C_c(Ω)` test
function. Setwise nonnegativity on measurable sets and distributional nonnegativity against
nonnegative `C_c(Ω)` tests are equivalent for finite signed measures supported in `Ω` by Jordan
decomposition and inner/outer Borel regularity on `ℝ × ℝ`. -/
theorem rectangle_bv_deriv_x_add_density_nonneg_of_tendsto {a b c d : ℝ}
    {f : ℕ → ℝ × ℝ → ℝ} {f_lim g : ℝ × ℝ → ℝ}
    {μ_x : ℕ → SignedMeasure (ℝ × ℝ)} {ν_x : SignedMeasure (ℝ × ℝ)}
    (hf : ∀ k, MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1)))
    (hvar : (⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1))) < ⊤)
    (hL1 : Tendsto (fun k => eLpNorm (f k - f_lim) 1
      (volume.restrict (Ioo a b ×ˢ Ioo c d))) atTop (𝓝 0))
    (hg : IntegrableOn g (Ioo a b ×ˢ Ioo c d) volume)
    (hμ_x_disj : ∀ k A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x k A = 0)
    (hμ_x_ibp : ∀ k (ζ : ℝ × ℝ → ℝ), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f k z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂(μ_x k).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(μ_x k).toJordanDecomposition.negPart))
    (hν_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → ν_x A = 0)
    (hν_x_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f_lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart))
    (hnonneg : ∀ k A, MeasurableSet A →
      0 ≤ μ_x k A + ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), g z) :
    (∀ A, MeasurableSet A →
      IntegrableOn g (A ∩ (Ioo a b ×ˢ Ioo c d)) volume ∧
      0 ≤ ν_x A + ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), g z) ∧
    ∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d → (∀ z, 0 ≤ ζ z) →
      Integrable ζ ν_x.toJordanDecomposition.posPart ∧
      Integrable ζ ν_x.toJordanDecomposition.negPart ∧
      IntegrableOn (fun z => ζ z * g z) (Ioo a b ×ˢ Ioo c d) volume ∧
      0 ≤ ((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart) +
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * g z := by
  sorry

/-- **`W^{1,1}` identification of BV derivative measures on a rectangle** (Definition 3.4,
`BV_functions`, `main.tex` lines 901–909, and Corollary 3.20, `cor:compactness`, lines 1309–1311
of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*): if `f, f_t, f_x` are
integrable on `Ω = Ioo a b ×ˢ Ioo c d` and satisfy the weak-derivative integration-by-parts
identities against `C_c^1(Ω)`, then `f` belongs to `MemBV` on `Ω` with variation bounded by
`∫_Ω |f_t| + ∫_Ω |f_x|`, and the signed measures `μ_t₀ = (volume.restrict Ω).withDensityᵥ f_t`
and `μ_x₀ = (volume.restrict Ω).withDensityᵥ f_x` evaluate on measurable sets `A` to
`∫_{A ∩ Ω} f_t` and `∫_{A ∩ Ω} f_x`, vanish on measurable sets disjoint from `Ω`, integrate
continuous compactly supported functions as `∫_Ω ζ f_t` and `∫_Ω ζ f_x`, and uniquely coincide
with any signed derivative measures of `f` on `Ω`. -/
theorem rectangle_bv_derivatives_of_weakDeriv {a b c d : ℝ}
    {f f_t f_x : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hft : IntegrableOn f_t (Ioo a b ×ˢ Ioo c d) volume)
    (hfx : IntegrableOn f_x (Ioo a b ×ˢ Ioo c d) volume)
    (hibp_t : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -(∫ z in Ioo a b ×ˢ Ioo c d, f_t z * ζ z))
    (hibp_x : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -(∫ z in Ioo a b ×ˢ Ioo c d, f_x z * ζ z)) :
    let μ_t₀ : SignedMeasure (ℝ × ℝ) :=
      (volume.restrict (Ioo a b ×ˢ Ioo c d)).withDensityᵥ f_t
    let μ_x₀ : SignedMeasure (ℝ × ℝ) :=
      (volume.restrict (Ioo a b ×ˢ Ioo c d)).withDensityᵥ f_x
    MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)) ∧
    variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)) ≤
        (∫⁻ z in Ioo a b ×ˢ Ioo c d, ‖f_t z‖ₑ) +
          ∫⁻ z in Ioo a b ×ˢ Ioo c d, ‖f_x z‖ₑ ∧
    (∀ A, MeasurableSet A →
      μ_t₀ A = ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), f_t z) ∧
    (∀ A, MeasurableSet A →
      μ_x₀ A = ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), f_x z) ∧
    (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) →
      μ_t₀ A = 0 ∧ μ_x₀ A = 0) ∧
    (∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
      Integrable ζ μ_t₀.toJordanDecomposition.posPart ∧
      Integrable ζ μ_t₀.toJordanDecomposition.negPart ∧
      Integrable ζ μ_x₀.toJordanDecomposition.posPart ∧
      Integrable ζ μ_x₀.toJordanDecomposition.negPart ∧
      IntegrableOn (fun z => ζ z * f_t z) (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => ζ z * f_x z) (Ioo a b ×ˢ Ioo c d) volume ∧
      ((∫ z, ζ z ∂μ_t₀.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂μ_t₀.toJordanDecomposition.negPart) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * f_t z ∧
      ((∫ z, ζ z ∂μ_x₀.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂μ_x₀.toJordanDecomposition.negPart) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * f_x z) ∧
    ∀ μ_t μ_x : SignedMeasure (ℝ × ℝ),
      (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) →
        μ_t A = 0 ∧ μ_x A = 0) →
      (∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart)) →
      μ_t = μ_t₀ ∧ μ_x = μ_x₀ := by
  sorry

end AnalysisBase.BoundedVariation
