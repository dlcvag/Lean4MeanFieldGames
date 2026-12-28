/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary

/-!
# Open sets with Lipschitz or `C¹` boundary, by graph charts

An open set `Ω` of `ℝ^(n+1)` has a Lipschitz (respectively `C¹`) boundary when, near each point
of `frontier Ω`, after a rigid motion, `Ω` is the region strictly above the graph of a Lipschitz
(respectively `C¹`) function of the other `n` coordinates (the first coordinate is the normal
one).  This is the setting of Evans, *Partial Differential Equations*, 2nd ed., Appendix C.1, and
Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2.

The charts are written in the form in which traces on epigraphs are stated: the region above a
graph in `WithLp 2 (ℝ × E)`, with the first coordinate normal.

## Main definitions

* `graphRegion φ`: the points `x` with `φ x.snd < x.fst`.
* `LipschitzChart n`: a rigid motion `ℝ^(n+1) ≃ ℝ × ℝ^n` with a Lipschitz graph and a radius.
* `LipschitzChart.Fits c Ω x`: `c` straightens `Ω` into the region above the graph near `x`.
* `HasLipschitzBoundary Ω`, `HasC1Boundary Ω`.
* `splitFirst n`: the linear isometry separating the first coordinate.

## Main results

* `HasC1Boundary.hasLipschitzBoundary`.
* `exists_finite_chart_cover`: a bounded set with Lipschitz boundary has a finite cover of its
  frontier by chart balls, with one Lipschitz constant.
* `LipschitzChart.Fits.image_frontier_inter`, `LipschitzChart.Fits.image_compl_closure_inter`:
  in a chart, the frontier is the graph and the exterior is strictly below it.
* `hasLipschitzBoundary_preimage_graphRegion`, `hasLipschitzBoundary_halfSpace`.
* `HasLipschitzBoundary.image_affineIsometryEquiv`.
-/

open Metric Set
open scoped NNReal

namespace AnalysisBase.Domains

/-- Result 1: a `C¹` boundary is a Lipschitz boundary. -/
theorem HasC1Boundary.hasLipschitzBoundary {n : ℕ} {Ω : Set (Ambient (n + 1))}
    (h : HasC1Boundary Ω) : HasLipschitzBoundary Ω := fun x hx =>
  let ⟨c, hc, _⟩ := h x hx
  ⟨c, hc⟩

/-- Result 2 (finite cover): if `Ω` is bounded with Lipschitz boundary, finitely many chart balls
centred on `frontier Ω` cover `frontier Ω`, and one constant `K` bounds all the Lipschitz
constants. -/
theorem exists_finite_chart_cover {n : ℕ} {Ω : Set (Ambient (n + 1))}
    (hb : Bornology.IsBounded Ω) (h : HasLipschitzBoundary Ω) :
    ∃ (t : Finset (frontier Ω)) (c : frontier Ω → LipschitzChart n) (K : ℝ≥0),
      (∀ x ∈ t, (c x).Fits Ω x ∧ (c x).lip ≤ K) ∧
        frontier Ω ⊆ ⋃ x ∈ t, ball (x : Ambient (n + 1)) (c x).radius := by
  classical
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose c hc using fun x : frontier Ω => h x x.2
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun x : frontier Ω => ball (x : Ambient (n + 1)) (c x).radius) (fun x => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (c ⟨y, hy⟩).radius_pos⟩)
  exact ⟨t, c, t.sup fun x => (c x).lip,
    fun x hx => ⟨hc x, Finset.le_sup (f := fun x => (c x).lip) hx⟩, ht⟩

section GraphRegion

variable {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ}

theorem isOpen_graphRegion (hφ : Continuous φ) : IsOpen (graphRegion φ) :=
  isOpen_lt (hφ.comp (WithLp.continuous_snd 2 ℝ E)) (WithLp.continuous_fst 2 ℝ E)

/-- The closure of the region above a continuous graph is the region on or above it. -/
theorem closure_graphRegion (hφ : Continuous φ) :
    closure (graphRegion φ) = {y | φ y.snd ≤ y.fst} := by
  refine Set.Subset.antisymm
    (closure_lt_subset_le (hφ.comp (WithLp.continuous_snd 2 ℝ E)) (WithLp.continuous_fst 2 ℝ E)) ?_
  intro y hy
  have hcont : Continuous fun t : ℝ => (WithLp.toLp 2 (y.fst + t, y.snd) : WithLp 2 (ℝ × E)) :=
    (WithLp.prod_continuous_toLp 2 ℝ E).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)
  have hlim : Filter.Tendsto (fun t : ℝ => (WithLp.toLp 2 (y.fst + t, y.snd) : WithLp 2 (ℝ × E)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
    have h0 : (WithLp.toLp 2 (y.fst + 0, y.snd) : WithLp 2 (ℝ × E)) = y :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at this
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change φ y.snd < y.fst + t
  have ht' : (0 : ℝ) < t := ht
  have hy' : φ y.snd ≤ y.fst := hy
  linarith

/-- The frontier of the region above a continuous graph is the graph. -/
theorem frontier_graphRegion (hφ : Continuous φ) :
    frontier (graphRegion φ) = {y | y.fst = φ y.snd} := by
  rw [(isOpen_graphRegion hφ).frontier_eq, closure_graphRegion hφ]
  ext y
  simp only [mem_sdiff, mem_ofPred_eq, graphRegion, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  · intro h
    exact ⟨h.ge, h.le⟩

/-- The complement of the closure of the region above a continuous graph is the region strictly
below it. -/
theorem compl_closure_graphRegion (hφ : Continuous φ) :
    (closure (graphRegion φ))ᶜ = {y | y.fst < φ y.snd} := by
  rw [closure_graphRegion hφ]
  ext y
  simp

end GraphRegion

namespace LipschitzChart

variable {n : ℕ} {Ω : Set (Ambient (n + 1))} {x : Ambient (n + 1)} {c : LipschitzChart n}

theorem continuous_graph (c : LipschitzChart n) : Continuous c.graph := c.lipschitz.continuous

theorem isOpen_image_ball (c : LipschitzChart n) (x : Ambient (n + 1)) :
    IsOpen (c.motion '' ball x c.radius) := by
  have := c.motion.toHomeomorph.isOpenMap _ (isOpen_ball (x := x) (ε := c.radius))
  simpa only [AffineIsometryEquiv.coe_toHomeomorph] using this

theorem image_frontier (c : LipschitzChart n) (s : Set (Ambient (n + 1))) :
    c.motion '' frontier s = frontier (c.motion '' s) := by
  have := c.motion.toHomeomorph.image_frontier s
  simpa only [AffineIsometryEquiv.coe_toHomeomorph] using this

theorem image_closure (c : LipschitzChart n) (s : Set (Ambient (n + 1))) :
    c.motion '' closure s = closure (c.motion '' s) := by
  have := c.motion.toHomeomorph.image_closure s
  simpa only [AffineIsometryEquiv.coe_toHomeomorph] using this

/-- Result 3, frontier: in a fitting chart the motion maps `frontier Ω ∩ ball x r` onto the graph
intersected with the image of the ball. -/
theorem Fits.image_frontier_inter (h : c.Fits Ω x) :
    c.motion '' (frontier Ω ∩ ball x c.radius) =
      {y | y.fst = c.graph y.snd} ∩ c.motion '' ball x c.radius := by
  have hU : IsOpen (ball x c.radius) := isOpen_ball
  have hV := c.isOpen_image_ball x
  rw [← frontier_inter_open_inter hU, Set.image_inter c.motion.injective, image_frontier, h,
    frontier_inter_open_inter hV, frontier_graphRegion c.continuous_graph]

/-- Result 3, exterior: in a fitting chart the motion maps `(closure Ω)ᶜ ∩ ball x r` onto the
region strictly below the graph intersected with the image of the ball. -/
theorem Fits.image_compl_closure_inter (h : c.Fits Ω x) :
    c.motion '' ((closure Ω)ᶜ ∩ ball x c.radius) =
      {y | y.fst < c.graph y.snd} ∩ c.motion '' ball x c.radius := by
  have hU : IsOpen (ball x c.radius) := isOpen_ball
  have hV := c.isOpen_image_ball x
  have hG := isOpen_graphRegion c.continuous_graph
  have h1 : ball x c.radius ∩ closure Ω = ball x c.radius ∩ closure (Ω ∩ ball x c.radius) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      refine ⟨hz.1, ?_⟩
      have := hU.inter_closure hz
      rwa [Set.inter_comm] at this
    · exact Set.inter_subset_inter_right _ (closure_mono Set.inter_subset_left)
  have hcl : c.motion '' ball x c.radius ∩
      closure (graphRegion c.graph ∩ c.motion '' ball x c.radius)
      = c.motion '' ball x c.radius ∩ closure (graphRegion c.graph) := by
    refine Set.Subset.antisymm
      (Set.inter_subset_inter_right _ (closure_mono Set.inter_subset_left)) ?_
    intro z hz
    refine ⟨hz.1, ?_⟩
    have := hV.inter_closure hz
    rwa [Set.inter_comm] at this
  have h2 : c.motion '' (ball x c.radius ∩ closure Ω) =
      c.motion '' ball x c.radius ∩ {y | c.graph y.snd ≤ y.fst} := by
    rw [h1, Set.image_inter c.motion.injective, image_closure, h, hcl,
      closure_graphRegion c.continuous_graph]
  have h3 : (closure Ω)ᶜ ∩ ball x c.radius = ball x c.radius \ (ball x c.radius ∩ closure Ω) := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
    tauto
  rw [h3, Set.image_sdiff c.motion.injective, h2]
  ext z
  simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_and, not_le]
  tauto

end LipschitzChart

/-- Result 4 (not vacuous): the region above a Lipschitz graph, pulled back by any rigid motion,
has a Lipschitz boundary. -/
theorem hasLipschitzBoundary_preimage_graphRegion {n : ℕ} (e : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n)
    {φ : Ambient n → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    HasLipschitzBoundary (e ⁻¹' graphRegion φ) := by
  intro x _
  refine ⟨⟨e, φ, K, 1, hφ, one_pos⟩, ?_⟩
  change e '' (e ⁻¹' graphRegion φ ∩ ball x 1) = graphRegion φ ∩ e '' ball x 1
  rw [Set.inter_comm, Set.image_inter_preimage, Set.inter_comm]

/-- The linear isometry separating the first coordinate of `ℝ^(n+1)` from the others. -/
noncomputable def splitFirst (n : ℕ) : Ambient (n + 1) ≃ₗᵢ[ℝ] ChartSpace n where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin n => x i.succ))
  invFun y := WithLp.toLp 2 (Fin.cons y.fst (WithLp.ofLp y.snd))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv y := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp
    · ext i
      simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin n => x i.succ)) : ChartSpace n)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

@[simp] theorem splitFirst_apply (n : ℕ) (x : Ambient (n + 1)) :
    splitFirst n x = WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin n => x i.succ)) := rfl

/-- The open half-space `{x | 0 < x 0}` has a Lipschitz boundary. -/
theorem hasLipschitzBoundary_halfSpace (n : ℕ) :
    HasLipschitzBoundary {x : Ambient (n + 1) | 0 < x 0} := by
  have h := hasLipschitzBoundary_preimage_graphRegion
    (splitFirst n).toAffineIsometryEquiv (φ := fun _ : Ambient n => (0 : ℝ)) (K := 0)
    (LipschitzWith.const 0)
  have e : {x : Ambient (n + 1) | 0 < x 0} =
      (splitFirst n).toAffineIsometryEquiv ⁻¹' graphRegion (fun _ : Ambient n => (0 : ℝ)) := by
    ext x
    exact Iff.rfl
  rw [e]
  exact h

/-- Result 5 (invariance): the image of a set with Lipschitz boundary under a rigid motion of
`ℝ^(n+1)` has a Lipschitz boundary. -/
theorem HasLipschitzBoundary.image_affineIsometryEquiv {n : ℕ} {Ω : Set (Ambient (n + 1))}
    (h : HasLipschitzBoundary Ω) (T : Ambient (n + 1) ≃ᵃⁱ[ℝ] Ambient (n + 1)) :
    HasLipschitzBoundary (T '' Ω) := by
  intro x' hx'
  have hfr : frontier (T '' Ω) = T '' frontier Ω := by
    have := T.toHomeomorph.image_frontier Ω
    simp only [AffineIsometryEquiv.coe_toHomeomorph] at this
    exact this.symm
  rw [hfr] at hx'
  obtain ⟨x, hx, rfl⟩ := hx'
  obtain ⟨c, hc⟩ := h x hx
  refine ⟨⟨T.symm.trans c.motion, c.graph, c.lip, c.radius, c.lipschitz, c.radius_pos⟩, ?_⟩
  have hb : T '' ball x c.radius = ball (T x) c.radius := by
    simpa using T.toIsometryEquiv.image_ball x c.radius
  have e1 : ∀ a, (T.symm.trans c.motion) (T a) = c.motion a := fun a => by simp
  change (T.symm.trans c.motion) '' (T '' Ω ∩ ball (T x) c.radius) =
    graphRegion c.graph ∩ (T.symm.trans c.motion) '' ball (T x) c.radius
  rw [← hb, ← Set.image_inter T.injective, Set.image_image, Set.image_image]
  simp only [e1]
  exact hc

section Ball

/-- A smooth bump on `ℝ^n` equal to `1` on the closed ball of radius `R / 2` and supported in the
ball of radius `3 R / 4`. -/
noncomputable def ballBump (n : ℕ) {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ambient n) :=
  ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩

/-- A `C¹` compactly supported function equal to `-√(R² - |y|²)` for `|y| ≤ R / 2`: the lower
hemisphere as a graph, cut off. -/
noncomputable def ballGraph (n : ℕ) {R : ℝ} (hR : 0 < R) (y : Ambient n) : ℝ :=
  ballBump n hR y * -Real.sqrt (R ^ 2 - ‖y‖ ^ 2)

theorem ballGraph_eq (n : ℕ) {R : ℝ} (hR : 0 < R) {y : Ambient n} (hy : ‖y‖ ≤ R / 2) :
    ballGraph n hR y = -Real.sqrt (R ^ 2 - ‖y‖ ^ 2) := by
  have : ballBump n hR y = 1 :=
    (ballBump n hR).one_of_mem_closedBall (by simpa [ballBump] using hy)
  simp [ballGraph, this]

theorem contDiff_ballGraph (n : ℕ) {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (ballGraph n hR) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < R
  · have h1 : ContDiffAt ℝ 1 (ballBump n hR) y := (ballBump n hR).contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun y : Ambient n => -Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) y := by
      refine ContDiffAt.neg (ContDiffAt.sqrt ?_ ?_)
      · exact contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
      · have : ‖y‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg y]
        linarith
    exact h1.mul h2
  · have hopen : IsOpen {y' : Ambient n | 3 * R / 4 < ‖y'‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : ∀ᶠ y' in nhds y, ballGraph n hR y' = 0 := by
      have hmem : y ∈ {y' : Ambient n | 3 * R / 4 < ‖y'‖} := by
        change 3 * R / 4 < ‖y‖
        linarith [not_lt.1 hy]
      filter_upwards [hopen.mem_nhds hmem] with y' hy'
      have h0 : ballBump n hR y' = 0 :=
        (ballBump n hR).zero_of_le_dist (by
          change 3 * R / 4 ≤ dist y' 0
          rw [dist_zero_right]
          exact le_of_lt hy')
      simp [ballGraph, h0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem exists_lipschitzWith_ballGraph (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ K, LipschitzWith K (ballGraph n hR) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (ballBump n hR).hasCompactSupport.mul_right
    (contDiff_ballGraph n hR) one_ne_zero

/-- A fitting `C¹` chart of a ball at a point of its boundary sphere. -/
theorem exists_ballChart {n : ℕ} (z p : Ambient (n + 1)) {R : ℝ} (hR : 0 < R)
    (hp : dist p z = R) :
    ∃ c : LipschitzChart n, c.Fits (ball z R) p ∧ ContDiff ℝ 1 c.graph := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_ballGraph n hR
  set v : Ambient (n + 1) := p - z with hvdef
  set w : Ambient (n + 1) := (-R) • EuclideanSpace.single 0 (1 : ℝ) with hwdef
  have hv : ‖v‖ = ‖w‖ := by
    rw [hvdef, ← dist_eq_norm, hp, hwdef, norm_smul, PiLp.norm_single]
    simp [abs_of_pos hR]
  set ρ : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1) := Submodule.reflection (ℝ ∙ (v - w))ᗮ with hρdef
  have hρ : ρ v = w := Submodule.reflection_sub hv
  set M : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n :=
    (AffineIsometryEquiv.constVAdd ℝ (Ambient (n + 1)) (-z)).trans
      (ρ.trans (splitFirst n)).toAffineIsometryEquiv with hMdef
  refine ⟨⟨M, ballGraph n hR, K, R / 2, hK, by positivity⟩, ?_, contDiff_ballGraph n hR⟩
  change M '' (ball z R ∩ ball p (R / 2)) = graphRegion (ballGraph n hR) ∩ M '' ball p (R / 2)
  have hMz : M z = 0 := by simp [hMdef]; rfl
  have hMp : M p = splitFirst n w := by
    have : M p = splitFirst n (ρ (p - z)) := by
      simp [hMdef, neg_add_eq_sub]
    rw [this, ← hρ]
  have himg : ∀ (q : Ambient (n + 1)) (r : ℝ), M '' ball q r = ball (M q) r := fun q r => by
    simpa using M.toIsometryEquiv.image_ball q r
  have hq1 : (splitFirst n w).fst = -R := by simp [hwdef]
  have hq2 : (splitFirst n w).snd = 0 := by
    ext i
    simp [hwdef]
  have key : ∀ y : ChartSpace n, dist y (splitFirst n w) < R / 2 →
      (dist y 0 < R ↔ ballGraph n hR y.snd < y.fst) := by
    intro y hy
    have hq : ‖y - splitFirst n w‖ ^ 2 = (y.fst + R) ^ 2 + ‖y.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, hq1, hq2]
      simp [Real.norm_eq_abs, sq_abs]
    have hy0 : ‖y‖ ^ 2 = y.fst ^ 2 + ‖y.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hd : dist y (splitFirst n w) ^ 2 < (R / 2) ^ 2 :=
      pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
    rw [dist_eq_norm, hq] at hd
    have hd0 : 0 ≤ ‖y.snd‖ := norm_nonneg _
    have hd1 : ‖y.snd‖ ≤ R / 2 := by nlinarith
    have hs : y.fst < 0 := by nlinarith
    rw [dist_zero_right, ballGraph_eq n hR hd1, ← sq_lt_sq₀ (norm_nonneg y) hR.le, hy0, neg_lt,
      Real.lt_sqrt (by linarith)]
    constructor <;> intro h <;> nlinarith
  rw [Set.image_inter M.injective, himg, himg, hMz, hMp]
  ext y
  simp only [mem_inter_iff, mem_ball, graphRegion, mem_ofPred_eq]
  exact ⟨fun h => ⟨(key y h.2).1 h.1, h.2⟩, fun h => ⟨(key y h.2).2 h.1, h.2⟩⟩

/-- Result 6 (stretch): an open ball has a `C¹` boundary. -/
theorem hasC1Boundary_ball {n : ℕ} (z : Ambient (n + 1)) {R : ℝ} (hR : 0 < R) :
    HasC1Boundary (ball z R) := by
  intro p hp
  rw [frontier_ball z hR.ne'] at hp
  exact exists_ballChart z p hR (mem_sphere.1 hp)

end Ball

end AnalysisBase.Domains
