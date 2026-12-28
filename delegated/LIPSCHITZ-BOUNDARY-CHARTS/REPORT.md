# Report: LIPSCHITZ-BOUNDARY-CHARTS

## Definitions and why
See `PROPOSAL.md` for the exact signatures. `graphRegion φ = {x | φ x.snd < x.fst}` on `WithLp 2 (ℝ × E)`.
`LipschitzChart n` is a structure (affine isometry equiv `Ambient (n+1) ≃ᵃⁱ[ℝ] ChartSpace n`, graph, `lip : ℝ≥0`,
`radius`, proofs): the finite-cover result needs a chart per point with its own constant to take a maximum over,
and a structure lets a cover choose one chart per point. `Fits` is the relation to `Ω`, `x`.
`HasLipschitzBoundary`/`HasC1Boundary` quantify over `frontier Ω`; the `C¹` graph is also globally Lipschitz
(bundled in the chart), no loss locally. The design needed no change; no universe or `Fin (n+1)` problems.

## Proved (all in `lean/AnalysisBase/Domains/LipschitzBoundary.lean`)
1. `HasC1Boundary.hasLipschitzBoundary`
2. `exists_finite_chart_cover` (finite subcover via `IsCompact.elim_finite_subcover`, `K` = sup of constants)
3. `LipschitzChart.Fits.image_frontier_inter`, `LipschitzChart.Fits.image_compl_closure_inter`
   (with `isOpen_graphRegion`, `closure_graphRegion`, `frontier_graphRegion`, `compl_closure_graphRegion`)
4. `hasLipschitzBoundary_preimage_graphRegion`, `hasLipschitzBoundary_halfSpace` (via `splitFirst n`)
5. `HasLipschitzBoundary.image_affineIsometryEquiv`
6. (partial) `hasC1Boundary_ball` for any ball `ball z R`, `R > 0` (`exists_ballChart`, `ballGraph`, `ballBump`).

## Not done
* Open box has Lipschitz boundary: not attempted. At a corner the chart needs a rotation taking a diagonal
  direction to the first axis, with a max/min graph, and the faces need coordinate permutations; this is a
  separate piece of work (an explicit rotation in dimension `n+1` plus piecewise graphs).

## What Mathlib had
`AffineIsometryEquiv`, `Homeomorph.image_frontier/closure`, `frontier_inter_open_inter`, `IsOpen.inter_closure`,
`closure_lt_subset_le`, `IsometryEquiv.image_ball`, `Submodule.reflection_sub`, `ContDiffBump`,
`ContDiff.lipschitzWith_of_hasCompactSupport`. No isometry splitting off the first coordinate of
`EuclideanSpace ℝ (Fin (n+1))` was found, so `splitFirst` is built here.

## Unsure / notes
* `Fits` does not require `x ∈ frontier Ω` or `x` in the chart's image; it is only used at frontier points.
* The finite cover is stated over the subtype `frontier Ω` (so that the chart function is total).
* Vacuity: none that I know of (no `fderiv` or integral); `HasLipschitzBoundary ∅` and for `univ` hold trivially
  (empty frontier), which is intended.
