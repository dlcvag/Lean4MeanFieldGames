/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary

/-!
# Challenge: surface integrals on a `C²` domain as limits of strip averages

`Ω` is a bounded open subset of `ℝ^(n+1)` whose signed distance to the boundary,
`d x = dist(x, ∂Ω)` for `x ∈ Ω` and `d x = -dist(x, ∂Ω)` otherwise, is of class `C²` on an open
set containing `∂Ω`. For every continuous `φ`, the averages of `φ` over the inner strips
`{x ∈ Ω | dist(x, ∂Ω) < ε}`, divided by the width `ε`, converge to the integral of `φ` over `∂Ω`
against the `n`-dimensional Euclidean Hausdorff measure `μHE[n]` (Mathlib's Hausdorff measure,
normalized to agree with Lebesgue measure on `n`-dimensional subspaces).

This identifies the surface measure of a `C²` domain obtained from strip limits (the measure used
for the smooth-domain theorem of Gomes and Ricciardi) with the Hausdorff surface measure.
-/

open MeasureTheory Metric Filter Topology

namespace AnalysisBase.Domains

/-- **Surface integrals as limits of strip averages.** For a bounded open `Ω ⊆ ℝ^(n+1)` whose
signed distance to the boundary is `C²` on an open set `U ⊇ ∂Ω`, and continuous `φ`,
`ε⁻¹ ∫_{x ∈ Ω, dist(x, ∂Ω) < ε} φ → ∫_{∂Ω} φ dμHE[n]` as `ε → 0⁺`. -/
theorem tendsto_strip_average_euclideanHausdorff {n : ℕ} {Ω U : Set (Ambient (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hU : IsOpen U) (hFU : frontier Ω ⊆ U)
    (hd : ContDiffOn ℝ 2 (fun x => open Classical in
      if x ∈ Ω then infDist x (frontier Ω) else -infDist x (frontier Ω)) U)
    {φ : Ambient (n + 1) → ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in {x | x ∈ Ω ∧ infDist x (frontier Ω) < ε}, φ x)
      (𝓝[>] 0) (𝓝 (∫ x in frontier Ω, φ x ∂(μHE[n] : Measure (Ambient (n + 1))))) := by
  sorry

end AnalysisBase.Domains
