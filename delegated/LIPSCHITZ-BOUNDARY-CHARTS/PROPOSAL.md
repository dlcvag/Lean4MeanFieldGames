# Proposal: LIPSCHITZ-BOUNDARY-CHARTS

File: `lean/AnalysisBase/Domains/LipschitzBoundary.lean`, namespace `AnalysisBase.Domains`, `import Mathlib` only.
Notation: `Ambient n := EuclideanSpace ℝ (Fin n)`, `ChartSpace n := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))` (both `abbrev`).

## Definitions

```lean
def graphRegion {E : Type*} (φ : E → ℝ) : Set (WithLp 2 (ℝ × E)) := {x | φ x.snd < x.fst}

structure LipschitzChart (n : ℕ) where
  motion : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n
  graph : Ambient n → ℝ
  lip : ℝ≥0
  radius : ℝ
  lipschitz : LipschitzWith lip graph
  radius_pos : 0 < radius

def LipschitzChart.Fits (c : LipschitzChart n) (Ω : Set (Ambient (n + 1))) (x : Ambient (n + 1)) : Prop :=
  c.motion '' (Ω ∩ ball x c.radius) = graphRegion c.graph ∩ c.motion '' ball x c.radius

def HasLipschitzBoundary (Ω : Set (Ambient (n + 1))) : Prop := ∀ x ∈ frontier Ω, ∃ c : LipschitzChart n, c.Fits Ω x
def HasC1Boundary (Ω : Set (Ambient (n + 1))) : Prop :=
  ∀ x ∈ frontier Ω, ∃ c : LipschitzChart n, c.Fits Ω x ∧ ContDiff ℝ 1 c.graph
```
The structure bundles the data (a chart carries its own Lipschitz constant, which the finite-cover result needs to take a maximum of); `Fits` is the relation to `Ω`. A chart is a structure rather than an existential so that a cover can pick one chart per point.

## Results

1. `HasC1Boundary.hasLipschitzBoundary (h : HasC1Boundary Ω) : HasLipschitzBoundary Ω`.
2. `exists_finite_chart_cover (hb : Bornology.IsBounded Ω) (h : HasLipschitzBoundary Ω) : ∃ (t : Finset (frontier Ω)) (c : frontier Ω → LipschitzChart n) (K : ℝ≥0), (∀ x ∈ t, (c x).Fits Ω x ∧ (c x).lip ≤ K) ∧ frontier Ω ⊆ ⋃ x ∈ t, ball (x : Ambient (n+1)) (c x).radius`.
3. `LipschitzChart.Fits.image_frontier_inter (h : c.Fits Ω x) : c.motion '' (frontier Ω ∩ ball x c.radius) = {y | y.fst = c.graph y.snd} ∩ c.motion '' ball x c.radius` and
   `LipschitzChart.Fits.image_compl_closure_inter (h : c.Fits Ω x) : c.motion '' ((closure Ω)ᶜ ∩ ball x c.radius) = {y | y.fst < c.graph y.snd} ∩ c.motion '' ball x c.radius`.
4. `hasLipschitzBoundary_preimage_graphRegion (e : Ambient (n+1) ≃ᵃⁱ[ℝ] ChartSpace n) (hφ : LipschitzWith K φ) : HasLipschitzBoundary (e ⁻¹' graphRegion φ)`; with `splitFirst n : Ambient (n+1) ≃ₗᵢ[ℝ] ChartSpace n`, `hasLipschitzBoundary_halfSpace (n) : HasLipschitzBoundary {x : Ambient (n+1) | 0 < x 0}`.
5. `HasLipschitzBoundary.image_affineIsometryEquiv (h : HasLipschitzBoundary Ω) (T : Ambient (n+1) ≃ᵃⁱ[ℝ] Ambient (n+1)) : HasLipschitzBoundary (T '' Ω)`.
6. (stretch) ball `C¹`, box Lipschitz: statements to be added only if 1 to 5 are done.

Auxiliary: `isOpen_graphRegion`, `closure_graphRegion`, `frontier_graphRegion`, `compl_closure_graphRegion` for continuous `φ`.

## Added during proving (result 6, ball part)

`hasC1Boundary_ball (z : Ambient (n+1)) {R : ℝ} (hR : 0 < R) : HasC1Boundary (ball z R)`, via
`exists_ballChart (z p) (hR) (hp : dist p z = R) : ∃ c : LipschitzChart n, c.Fits (ball z R) p ∧ ContDiff ℝ 1 c.graph`,
with graph `ballGraph n hR y = ballBump y * -√(R² - ‖y‖²)` (cut off by a `ContDiffBump`). The open box is not attempted.
