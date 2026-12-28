/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim

/-!
# Challenge: the general Itô formula (Øksendal, Theorem 4.2.1)

Target statement for Øksendal, *Stochastic Differential Equations*, Theorem 4.2.1: if
`dX = u dt + v dB` is an `n`-dimensional Itô process against an `m`-dimensional Brownian motion
`B`, and `g(t, x) = (g_1(t, x), …, g_p(t, x))` is a `C²` map from `[0, ∞) × ℝⁿ` into `ℝᵖ`, then
`Y(t) = g(t, X(t))` is again an Itô process, whose component number `k` is
`dY_k = ∂ₜg_k dt + ∑_i ∂ᵢg_k dX_i + ½ ∑_{i,j} ∂ᵢⱼg_k dX_i dX_j`, with `dB_i dB_j = δ_ij dt` and
`dB_i dt = dt dB_i = 0`. Substituting `dX_i = u_i dt + ∑_l v_il dB_l` gives
`dX_i dX_j = ∑_l v_il v_jl dt`, so that `Y` has drift
`∂ₜg_k + ∑_i ∂ᵢg_k u_i + ½ ∑_{i,j} ∂ᵢⱼg_k ∑_l v_il v_jl` and diffusion `∑_i ∂ᵢg_k v_il`.

* `B` is an `m`-dimensional Brownian motion for `ℱ` (`IsFilteredPreBrownianMotion`), jointly
  measurable in `(t, ω)`, with almost every path continuous: the book takes `B` to be a continuous
  version (its convention after Theorem 2.2.3).
* `X` is an `n`-dimensional Itô process (`IsItoProcessMultidim`), jointly measurable, adapted to
  `ℱ`, with almost every path continuous, as in the one-dimensional formula (`ItoFormula`).
* `g : ℝ → ℝⁿ → ℝᵖ` is `C²` on `[0, ∞) × ℝⁿ`. Its partial derivatives are taken along lines that
  lie in that set, so that none takes a junk value there: `∂ₜg(t, x)` is the derivative of
  `r ↦ g r x` within `[0, ∞)`, and `∂ᵢg(t, x)`, `∂ᵢⱼg(t, x)` are the derivatives of `g t` at `x` in
  the directions of the standard basis vectors `e_i` and then `e_j`.

* `AnalysisBase.Stochastic.isItoProcessMultidim_comp`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The general Itô formula** (Øksendal, Theorem 4.2.1): let `B` be an `m`-dimensional Brownian
motion for `ℱ`, jointly measurable and with almost every path continuous, and let `X` be the
`n`-dimensional Itô process `dX = u dt + v dB`, jointly measurable, adapted to `ℱ` and with almost
every path continuous. If `g(t, x)` is a `C²` map from `[0, ∞) × ℝⁿ` into `ℝᵖ`, then
`Y(t) = g(t, X(t))` is the `p`-dimensional Itô process with
`dY_k = (∂ₜg_k + ∑_i ∂ᵢg_k u_i + ½ ∑_{i,j} ∂ᵢⱼg_k ∑_l v_il v_jl) dt + ∑_l (∑_i ∂ᵢg_k v_il) dB_l`,
the derivatives of `g` taken at `(t, X(t))`. -/
theorem isItoProcessMultidim_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsItoProcessMultidim X u v B ℱ P) (hXm : Measurable (Function.uncurry X))
    (hXa : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    IsItoProcessMultidim (fun t ω ↦ g t (X t ω))
      (fun k t ω ↦ derivWithin (fun r ↦ g r (X t ω)) (Set.Ici 0) t k +
        ∑ i, fderiv ℝ (g t) (X t ω) (EuclideanSpace.single i 1) k * u i t ω +
        (∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ (g t) y (EuclideanSpace.single i 1)) (X t ω)
          (EuclideanSpace.single j 1) k * ∑ l, v i l t ω * v j l t ω) / 2)
      (fun k l t ω ↦ ∑ i, fderiv ℝ (g t) (X t ω) (EuclideanSpace.single i 1) k * v i l t ω)
      B ℱ P := by
  sorry

end AnalysisBase.Stochastic
