/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The coarea formula for a Lipschitz function, and integration over its level sets
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **Coarea formula for a scalar function** (Evans–Gariepy, Theorem 3.13(i), p. 140): for
`f : ℝ^n → ℝ` Lipschitz, `∫ |Df| dx = ∫_{-∞}^{∞} H^{n-1}({f = t}) dt` in `[0, ∞]`. Here
`|Df(x)| = ‖fderiv ℝ f x‖` is the operator norm of the functional, which is the Euclidean norm of
the gradient, and `H^{n-1}` is `μHE[n - 1]`. The book assumes `n ≥ 1` implicitly; for `n = 0` both
sides are `0`, so no hypothesis is added. -/
theorem lintegral_enorm_fderiv_eq_lintegral_euclideanHausdorffMeasure_preimage_singleton {n : ℕ}
    {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∫⁻ x, ‖fderiv ℝ f x‖ₑ ∂volume =
      ∫⁻ t : ℝ, (μHE[n - 1] : Measure (𝔼 n)) (f ⁻¹' {t}) ∂volume := by
  sorry

/-- **Integration over level sets of a scalar function** (Evans–Gariepy, Theorem 3.13(ii), p. 140):
for `f : ℝ^n → ℝ` Lipschitz with `ess inf |Df| > 0` and `g : ℝ^n → ℝ` `ℒⁿ`-summable,
`∫_{f > t} g dx = ∫_t^∞ (∫_{f = s} g / |Df| dH^{n-1}) ds` for every `t`. The conclusion also says
that `g / |Df|` is `H^{n-1}`-summable on `{f = s}` for a.e. `s` and that the inner integral is
integrable in `s` (the book's proof gives both, by Theorem 3.11), so that no Bochner junk value
is used. `|Df|` is `0` only on an `ℒⁿ`-null set under the hypothesis, and such a set meets almost
every level set in an `H^{n-1}`-null set (Lemma 3.5(iii)), so the division by `0` is harmless.
The hypothesis `ess inf |Df| > 0` is the literal one (an essential infimum in `[0, ∞]`). -/
theorem integrable_levelSet_div_and_integral_superlevelSet_eq {n : ℕ}
    {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hess : 0 < essInf (fun x => ‖fderiv ℝ f x‖ₑ) (volume : Measure (𝔼 n)))
    {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    (∀ᵐ s : ℝ, Integrable (fun x => g x / ‖fderiv ℝ f x‖)
        ((μHE[n - 1] : Measure (𝔼 n)).restrict (f ⁻¹' {s}))) ∧
      Integrable (fun s : ℝ =>
        ∫ x in f ⁻¹' {s}, g x / ‖fderiv ℝ f x‖ ∂(μHE[n - 1] : Measure (𝔼 n))) volume ∧
      ∀ t : ℝ, ∫ x in f ⁻¹' Ioi t, g x ∂volume =
        ∫ s in Ioi t,
          (∫ x in f ⁻¹' {s}, g x / ‖fderiv ℝ f x‖ ∂(μHE[n - 1] : Measure (𝔼 n))) ∂volume := by
  sorry

/-- **Derivative of the integral over a superlevel set** (Evans–Gariepy, Theorem 3.13(iii), p. 140):
under the hypotheses of Theorem 3.13(ii), for `ℒ¹`-a.e. `t`,
`d/dt ∫_{f > t} g dx = -∫_{f = t} g / |Df| dH^{n-1}`. -/
theorem ae_hasDerivAt_integral_superlevelSet {n : ℕ}
    {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hess : 0 < essInf (fun x => ‖fderiv ℝ f x‖ₑ) (volume : Measure (𝔼 n)))
    {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    ∀ᵐ t : ℝ, HasDerivAt (fun τ : ℝ => ∫ x in f ⁻¹' Ioi τ, g x ∂volume)
      (-(∫ x in f ⁻¹' {t}, g x / ‖fderiv ℝ f x‖ ∂(μHE[n - 1] : Measure (𝔼 n)))) t := by
  sorry

end AnalysisBase.GeometricMeasure
