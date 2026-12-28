/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Polar coordinates with the Hausdorff measure of spheres
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **Polar coordinates** (Evans–Gariepy, Theorem 3.12, p. 140), in the book's form: for
`n ≥ 1` and `g : ℝ^n → ℝ` `ℒⁿ`-summable, `∫ g dx = ∫_0^∞ (∫_{∂B(r)} g dH^{n-1}) dr`, with `∂B(r)`
the sphere of radius `r` about `0` and `H^{n-1}` equal to `μHE[n - 1]`. The conclusion also says
that `g` is `H^{n-1}`-summable on `∂B(r)` for a.e. `r > 0` and that the inner integral is
integrable on `(0, ∞)`. (`n = 0` is excluded: `∂B(r)` is empty and the formula is false.) The
library's `polar_coordinates_integral` is the same formula with Mathlib's `volume.toSphere` in
place of `H^{n-1}`; the link is `euclideanHausdorffMeasure_restrict_sphere_eq_map_toSphere`. -/
theorem integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure {n : ℕ} [NeZero n]
    {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        Integrable g ((μHE[n - 1] : Measure (𝔼 n)).restrict (Metric.sphere (0 : 𝔼 n) r))) ∧
      IntegrableOn (fun r : ℝ =>
        ∫ x in Metric.sphere (0 : 𝔼 n) r, g x ∂(μHE[n - 1] : Measure (𝔼 n))) (Ioi 0) volume ∧
      ∫ x, g x ∂volume =
        ∫ r in Ioi (0 : ℝ),
          (∫ x in Metric.sphere (0 : 𝔼 n) r, g x ∂(μHE[n - 1] : Measure (𝔼 n))) ∂volume := by
  sorry

/-- **Radial derivative of ball integrals** (Evans–Gariepy, Theorem 3.12, p. 140): for `n ≥ 1`
and `g` `ℒⁿ`-summable, `d/dr ∫_{B(r)} g dx = ∫_{∂B(r)} g dH^{n-1}` for `ℒ¹`-a.e. `r > 0`. -/
theorem ae_hasDerivAt_integral_ball_eq_integral_sphere_euclideanHausdorffMeasure {n : ℕ}
    [NeZero n] {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun s : ℝ => ∫ x in Metric.ball (0 : 𝔼 n) s, g x ∂volume)
        (∫ x in Metric.sphere (0 : 𝔼 n) r, g x ∂(μHE[n - 1] : Measure (𝔼 n))) r := by
  sorry

/-- **Mathlib's sphere measure is `H^{n-1}`** (the link between Mathlib's polar coordinates and
Evans–Gariepy, Theorem 3.12): for `n ≥ 1` and `r > 0`, `H^{n-1}` restricted to the sphere
`∂B(r)` is `r^{n-1}` times the image, under `u ↦ r u`, of `volume.toSphere` on the unit sphere.
The case `r = 1` says that `volume.toSphere` is `H^{n-1}` on the unit sphere. -/
theorem euclideanHausdorffMeasure_restrict_sphere_eq_map_toSphere {n : ℕ} [NeZero n]
    {r : ℝ} (hr : 0 < r) :
    (μHE[n - 1] : Measure (𝔼 n)).restrict (Metric.sphere (0 : 𝔼 n) r) =
      ENNReal.ofReal (r ^ (n - 1)) •
        Measure.map (fun u : Metric.sphere (0 : 𝔼 n) 1 => r • (u : 𝔼 n))
          (volume : Measure (𝔼 n)).toSphere := by
  sorry

end AnalysisBase.GeometricMeasure
