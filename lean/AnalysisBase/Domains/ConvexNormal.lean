/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarGaussGreen

/-!
# Star-shapedness of a convex `C²` domain in terms of the outer normal

Let `Ω` be convex, bounded and nonempty with a `C²` collar, and suppose `ball x₀ ρ ⊆ Ω`.  Then
for every `p ∈ frontier Ω`,
`⟪p - x₀, ν p⟫ ≥ ρ`, where `ν = outerNormal Ω = -∇d`.  This is the gradient inequality of the
concave function `d = signedDist Ω` at `p`, with `d p = 0` and `d x₀ ≥ ρ`.
-/

open MeasureTheory Set Filter Topology Metric

namespace AnalysisBase.Domains

set_option linter.unusedSectionVars false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- The gradient inequality for the concave function `signedDist Ω`: for `p` where it is
differentiable, `d x - d p ≤ D d(p) (x - p)`. -/
theorem signedDist_sub_le_fderiv (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hu : Ω ≠ univ) {p : E} (hp : DifferentiableAt ℝ (signedDist Ω) p) (x : E) :
    signedDist Ω x - signedDist Ω p ≤ fderiv ℝ (signedDist Ω) p (x - p) := by
  have hc := signedDist_concaveOn hconv hΩ hne hu
  set g : ℝ → ℝ := fun t => -signedDist Ω (AffineMap.lineMap p x t) with hg
  have hgc : ConvexOn ℝ univ g := by
    have h1 := hc.comp_affineMap (AffineMap.lineMap p x : ℝ →ᵃ[ℝ] E)
    have h2 : ((AffineMap.lineMap p x : ℝ →ᵃ[ℝ] E) ⁻¹' (univ : Set E)) = univ := preimage_univ
    rw [h2] at h1
    exact h1.neg
  have hline : HasDerivAt (fun t : ℝ => AffineMap.lineMap p x t) (x - p) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (x - p)).add_const p
    simpa [AffineMap.lineMap_apply_module'] using this
  have hd : HasDerivAt g (-fderiv ℝ (signedDist Ω) p (x - p)) 0 := by
    have h1 := hp.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    exact h1.neg
  have key := hgc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  rw [slope_def_field] at key
  simp [hg] at key
  rw [map_sub]
  linarith

section Collar

variable [Nontrivial E] {δ : ℝ} {U : Set E}

/-- **Star-shapedness in terms of the normal.**  If `ball x₀ ρ ⊆ Ω` for a convex bounded
`C²` domain `Ω`, then `⟪p - x₀, ν p⟫ ≥ ρ` for every `p ∈ frontier Ω`. -/
theorem le_inner_sub_outerNormal (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball x₀ ρ ⊆ Ω)
    {p : E} (hp : p ∈ frontier Ω) :
    ρ ≤ inner ℝ (p - x₀) (outerNormal Ω p) := by
  have hx₀ : x₀ ∈ Ω := hball (mem_ball_self hρ)
  have hne : Ω.Nonempty := ⟨x₀, hx₀⟩
  have hu : Ω ≠ univ := fun hu => NormedSpace.unbounded_univ ℝ E (hu ▸ hbdd)
  have hd0 : signedDist Ω p = 0 := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hp
  have hpU : p ∈ U := h.collar_subset (by
    change |signedDist Ω p| ≤ δ
    rw [hd0, abs_zero]; exact h.delta_pos.le)
  have hdiff : DifferentiableAt ℝ (signedDist Ω) p :=
    ((h.contDiffOn.differentiableOn (by norm_num)).differentiableAt (h.isOpen.mem_nhds hpU))
  have h1 := signedDist_sub_le_fderiv hconv h.isOpen_domain hne hu hdiff x₀
  have hρd : ρ ≤ signedDist Ω x₀ := by
    rw [signedDist_of_mem h.isOpen_domain h.frontier_nonempty hx₀]
    obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem Ω).1 hu
    rw [le_infDist ⟨b, hb⟩]
    intro y hy
    by_contra hlt
    push Not at hlt
    exact hy (hball (by rwa [mem_ball, dist_comm]))
  have h2 : fderiv ℝ (signedDist Ω) p (x₀ - p) =
      inner ℝ (gradient (signedDist Ω) p) (x₀ - p) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have h3 : inner ℝ (p - x₀) (outerNormal Ω p) = inner ℝ (gradient (signedDist Ω) p) (x₀ - p) := by
    simp only [outerNormal, inner_neg_right]
    rw [← inner_neg_left, neg_sub, real_inner_comm]
  rw [h3, ← h2]
  linarith

end Collar

end

end AnalysisBase.Domains
