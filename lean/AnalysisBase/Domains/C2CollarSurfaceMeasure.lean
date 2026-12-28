/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.C2CollarCharts
import AnalysisBase.Domains.C2CollarNormal
import AnalysisBase.Domains.C2CollarHausdorff

/-!
# The surface measure of a `C²` domain

For a bounded open `Ω ⊆ ℝ^(n+1)` with a `C²` collar (`C2Collar Ω δ U`), the three surface
notions of the library agree:

* `Ω` has a Lipschitz boundary (`C2Collar.hasLipschitzBoundary`), so the Lipschitz-domain theory
  (traces, Gauss–Green with `boundaryMeasure Ω`) applies to it;
* the collar normal `outerNormal Ω = -∇d` is an outward normal in the sense of `IsOutwardNormal`
  (`C2Collar.isOutwardNormal_outerNormal`);
* the collar surface measure, defined from strip limits by the Riesz–Markov–Kakutani theorem, is
  the Hausdorff surface measure `μHE[n]` restricted to `frontier Ω`
  (`C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff`).

The last fact is the bridge asked by the design of the smooth theorem of Gomes and Ricciardi
(`docs/drafts/GomesRicciardi2026/DESIGN-SMOOTH.md`, question 3): results proved with the collar
measure hold with `μHE[N-1]` on the boundary.

## Main results

* `C2Collar.collarSurfaceMeasure_eq_boundaryMeasure`
* `C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff`
* `tendsto_strip_average_euclideanHausdorff`: the same, as a limit of strip averages, stated
  without the collar API (the public form of the result)
-/

open MeasureTheory

namespace AnalysisBase.Domains

open AnalysisBase.Sobolev

variable {n : ℕ} {Ω U : Set (Ambient (n + 1))} {δ : ℝ}

/-- The collar surface measure of a bounded `C²` domain is the surface measure
`boundaryMeasure Ω` of the Lipschitz theory. -/
theorem C2Collar.collarSurfaceMeasure_eq_boundaryMeasure (h : C2Collar Ω δ U)
    (hb : Bornology.IsBounded Ω) :
    collarSurfaceMeasure Ω volume = boundaryMeasure Ω :=
  h.collarSurfaceMeasure_eq_boundaryMeasure_of_lipschitz hb h.hasLipschitzBoundary
    h.isOutwardNormal_outerNormal

/-- **The collar surface measure is the Hausdorff surface measure.** For a bounded open
`Ω ⊆ ℝ^(n+1)` with a `C²` collar, the collar surface measure built from strip limits is the
`n`-dimensional Euclidean Hausdorff measure `μHE[n]` restricted to `frontier Ω`. -/
theorem C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff (h : C2Collar Ω δ U)
    (hb : Bornology.IsBounded Ω) :
    collarSurfaceMeasure Ω volume =
      (μHE[n] : Measure (Ambient (n + 1))).restrict (frontier Ω) :=
  h.collarSurfaceMeasure_eq_euclideanHausdorff_of_lipschitz hb h.hasLipschitzBoundary
    h.isOutwardNormal_outerNormal

open Metric Filter Topology in
/-- **Surface integrals as limits of strip averages.** Let `Ω ⊆ ℝ^(n+1)` be bounded and open,
with signed distance `d` to its boundary (`dist(x, ∂Ω)` in `Ω`, `-dist(x, ∂Ω)` outside) of class
`C²` on an open set containing `∂Ω`. Then for every continuous `φ`,
`ε⁻¹ ∫_{x ∈ Ω, dist(x, ∂Ω) < ε} φ → ∫_{∂Ω} φ dμHE[n]` as `ε → 0⁺`. -/
theorem tendsto_strip_average_euclideanHausdorff {n : ℕ} {Ω U : Set (Ambient (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hU : IsOpen U) (hFU : frontier Ω ⊆ U)
    (hd : ContDiffOn ℝ 2 (fun x => open Classical in
      if x ∈ Ω then infDist x (frontier Ω) else -infDist x (frontier Ω)) U)
    {φ : Ambient (n + 1) → ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in {x | x ∈ Ω ∧ infDist x (frontier Ω) < ε}, φ x)
      (𝓝[>] 0) (𝓝 (∫ x in frontier Ω, φ x ∂(μHE[n] : Measure (Ambient (n + 1))))) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp
  have hd' : ContDiffOn ℝ 2 (signedDist Ω) U := hd
  obtain ⟨δ, U', h⟩ := (show IsC2Domain Ω from ⟨hΩ, hb, U, hU, hFU, hd'⟩).exists_collar hne
  have hF := h.frontier_nonempty
  have hset : ∀ ε : ℝ, {x | x ∈ Ω ∧ infDist x (frontier Ω) < ε} = innerStrip Ω ε := by
    intro ε
    ext x
    simp only [innerStrip, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨(signedDist_pos_iff hΩ hF).2 hx, by rwa [signedDist_of_mem_frontier_form hx]⟩
    · rintro ⟨hpos, hlt⟩
      have hx := (signedDist_pos_iff hΩ hF).1 hpos
      exact ⟨hx, by rwa [signedDist_of_mem_frontier_form hx] at hlt⟩
  obtain ⟨l, hl⟩ := tendsto_stripAvg (μ := volume) h hb hφ
  have hint := integral_collarSurfaceMeasure (μ := volume) h hb hφ
  rw [h.collarSurfaceMeasure_eq_euclideanHausdorff hb, stripLimit, hl.limUnder_eq] at hint
  simp_rw [hset]
  rw [hint]
  exact hl

end AnalysisBase.Domains
