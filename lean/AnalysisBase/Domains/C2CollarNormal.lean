/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CollarGaussGreen
import AnalysisBase.Domains.LipschitzGaussGreen

/-!
# The collar normal of a `C²` domain is an outward normal

For a `C²` collar `C2Collar Ω δ U` of a domain `Ω ⊆ ℝ^(n+1)`, the field `outerNormal Ω = -∇d`,
`d = signedDist Ω`, is an outward unit normal in the sense of `IsOutwardNormal`: it is Borel and,
in every graph chart `c` fitting `Ω` at a point, it equals the chart's normal `c.outwardNormal`
at `boundaryMeasure Ω`-almost every boundary point of the chart ball.

## Main results

* `C2Collar.outerNormal_boundaryPoint`: at a boundary point over a differentiability point `y` of
  the graph function, `-∇d = c.outwardNormal`.
* `C2Collar.isOutwardNormal_outerNormal`: the collar normal is an outward normal.

## Proof

In the chart, the boundary is the graph `(γ y, y)`, on which `d` vanishes.  Differentiating along
the graph shows that the chart image `q` of `∇d` is orthogonal to the tangent vectors
`(Dγ v, v)`, so `q = q₁ (1, -∇γ)`; `d > 0` above the graph gives `q₁ ≥ 0` and `‖∇d‖ = 1` gives
`q₁ = 1 / √(1 + |∇γ|²)`.  Hence `-∇d` is `c.outwardNormal`.  The graph function is differentiable
almost everywhere (Rademacher), and the boundary measure in a chart ball is the image of Lebesgue
measure under the graph map.
-/

open MeasureTheory Metric Set Filter Topology
open scoped Gradient InnerProductSpace

namespace AnalysisBase.Domains

open AnalysisBase.Sobolev

noncomputable section

variable {n : ℕ} {Ω : Set (Ambient (n + 1))} {δ : ℝ} {U : Set (Ambient (n + 1))}

/-- The point of `ℝ^(n+1)` in chart `c` over `y`: the rigid motion's inverse applied to
`(γ y, y)`. -/
def LipschitzChart.boundaryPoint (c : LipschitzChart n) (y : Ambient n) : Ambient (n + 1) :=
  c.motion.symm (graphPoint c.graph y)

theorem LipschitzChart.continuous_boundaryPoint (c : LipschitzChart n) :
    Continuous c.boundaryPoint :=
  c.motion.symm.continuous.comp (continuous_graphPoint c.continuous_graph)

theorem LipschitzChart.motion_boundaryPoint (c : LipschitzChart n) (y : Ambient n) :
    c.motion (c.boundaryPoint y) = graphPoint c.graph y :=
  c.motion.apply_symm_apply _

theorem LipschitzChart.outwardNormal_boundaryPoint (c : LipschitzChart n) (y : Ambient n) :
    c.outwardNormal (c.boundaryPoint y) =
      c.motion.linearIsometryEquiv.symm (graphNormal c.graph y) := by
  rw [LipschitzChart.outwardNormal, c.motion_boundaryPoint]
  rfl

/-- In a fitting chart, the point over `y` of a ball point lies on the frontier. -/
theorem LipschitzChart.Fits.boundaryPoint_mem_frontier {c : LipschitzChart n}
    {x₀ : Ambient (n + 1)} (hfit : c.Fits Ω x₀) {y : Ambient n}
    (hy : c.boundaryPoint y ∈ ball x₀ c.radius) : c.boundaryPoint y ∈ frontier Ω := by
  have hmem : graphPoint c.graph y ∈ c.motion '' (frontier Ω ∩ ball x₀ c.radius) := by
    rw [hfit.image_frontier_inter]
    exact ⟨rfl, c.boundaryPoint y, hy, c.motion_boundaryPoint y⟩
  obtain ⟨z, hz, hzw⟩ := hmem
  have : z = c.boundaryPoint y := by
    rw [LipschitzChart.boundaryPoint, ← hzw, c.motion.symm_apply_apply]
  exact this ▸ hz.1

/-- The inverse of a rigid motion is `w ↦ L.symm w + e.symm 0`. -/
theorem affineIsometryEquiv_symm_apply_eq_add {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ᵃⁱ[ℝ] F) (w : F) :
    e.symm w = e.linearIsometryEquiv.symm w + e.symm 0 := by
  apply e.injective
  rw [e.apply_symm_apply]
  have := e.map_vadd (e.symm 0) (e.linearIsometryEquiv.symm w)
  rw [vadd_eq_add, vadd_eq_add] at this
  rw [this]
  simp

theorem affineIsometryEquiv_hasFDerivAt_symm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ᵃⁱ[ℝ] F) (w : F) :
    HasFDerivAt (e.symm : F → E)
      (e.linearIsometryEquiv.symm.toContinuousLinearEquiv : F →L[ℝ] E) w := by
  have : (e.symm : F → E) = fun w => e.linearIsometryEquiv.symm w + e.symm 0 :=
    funext (affineIsometryEquiv_symm_apply_eq_add e)
  rw [this]
  exact (e.linearIsometryEquiv.symm.toContinuousLinearEquiv.hasFDerivAt).add_const _

/-- `‖q‖² = q₁² (1 + ‖∇γ‖²)` for `q = (q₁, -q₁ ∇γ)`, and so `q₁ = 1 / √(1 + ‖∇γ‖²)` when
`q₁ ≥ 0` and `‖q‖ = 1`. -/
theorem eq_neg_graphNormal_of_norm_eq_one {γ : Ambient n → ℝ} {y : Ambient n} {q : ChartSpace n}
    (hq : ‖q‖ = 1) (hperp : q.snd = -q.fst • ∇ γ y) (hpos : 0 ≤ q.fst) :
    q = -graphNormal γ y := by
  have hJ : 0 < √(1 + ‖∇ γ y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖q‖ ^ 2 = q.fst ^ 2 * (1 + ‖∇ γ y‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, hperp, norm_smul, norm_neg, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  have h1 : q.fst = (√(1 + ‖∇ γ y‖ ^ 2))⁻¹ := by
    have hsq : (q.fst * √(1 + ‖∇ γ y‖ ^ 2)) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← hn, hq, one_pow]
    have : q.fst * √(1 + ‖∇ γ y‖ ^ 2) = 1 := by
      have h0 : 0 ≤ q.fst * √(1 + ‖∇ γ y‖ ^ 2) := mul_nonneg hpos hJ.le
      nlinarith
    exact eq_inv_of_mul_eq_one_left this
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [graphNormal, h1]
  · simp [graphNormal, hperp, h1]

/-- The tangential part of the gradient: `⟪q, (Dγ v, v)⟫ = 0` forces `q.snd = -q.fst ∇γ`. -/
theorem snd_eq_of_forall_inner {γ : Ambient n → ℝ} {y : Ambient n} (q : ChartSpace n)
    (h : ∀ v : Ambient n, ⟪q, graphDeriv (fderiv ℝ γ y) v⟫_ℝ = 0) :
    q.snd = -q.fst • ∇ γ y := by
  have h2 : ∀ v : Ambient n, ⟪q.snd + q.fst • ∇ γ y, v⟫_ℝ = 0 := by
    intro v
    have := h v
    rw [graphDeriv_apply, WithLp.prod_inner_apply] at this
    simp only at this
    rw [inner_add_left, real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]
    simp only [real_inner_eq_re_inner] at this ⊢
    simpa [mul_comm, add_comm] using this
  have := h2 (q.snd + q.fst • ∇ γ y)
  rw [inner_self_eq_zero] at this
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left this

/-- **The collar normal in a chart.**  At the boundary point over a point `y` where the graph
function is differentiable, `-∇d` is the normal of the chart. -/
theorem C2Collar.outerNormal_boundaryPoint (h : C2Collar Ω δ U) {c : LipschitzChart n}
    {x₀ : Ambient (n + 1)} (hfit : c.Fits Ω x₀) {y : Ambient n}
    (hy : c.boundaryPoint y ∈ ball x₀ c.radius) (hγ : DifferentiableAt ℝ c.graph y) :
    outerNormal Ω (c.boundaryPoint y) = c.outwardNormal (c.boundaryPoint y) := by
  have hf0 : ∀ y', c.boundaryPoint y' ∈ ball x₀ c.radius → signedDist Ω (c.boundaryPoint y') = 0 :=
    fun y' hy' => (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2
      (hfit.boundaryPoint_mem_frontier hy')
  have hd0 : signedDist Ω (c.boundaryPoint y) = 0 := hf0 y hy
  have hXU : c.boundaryPoint y ∈ U := h.collar_subset (by
    change |signedDist Ω (c.boundaryPoint y)| ≤ δ
    rw [hd0, abs_zero]; exact h.delta_pos.le)
  have hdiff : DifferentiableAt ℝ (signedDist Ω) (c.boundaryPoint y) := h.differentiableAt hXU
  have hpn : ‖gradient (signedDist Ω) (c.boundaryPoint y)‖ = 1 := h.norm_gradient_eq_one hXU
  set L := c.motion.linearIsometryEquiv with hL
  set p := gradient (signedDist Ω) (c.boundaryPoint y) with hp
  set q : ChartSpace n := L p with hq
  have hqn : ‖q‖ = 1 := by rw [hq, LinearIsometryEquiv.norm_map, hpn]
  have key : ∀ w, ⟪q, w⟫_ℝ = fderiv ℝ (signedDist Ω) (c.boundaryPoint y) (L.symm w) := by
    intro w
    rw [fderiv_apply_eq_inner, ← L.inner_map_map p (L.symm w), L.apply_symm_apply]
  -- the tangential part: `d` vanishes along the graph
  have hperp : ∀ v : Ambient n, ⟪q, graphDeriv (fderiv ℝ c.graph y) v⟫_ℝ = 0 := by
    intro v
    have h1 : HasFDerivAt (fun y' => signedDist Ω (c.boundaryPoint y'))
        ((fderiv ℝ (signedDist Ω) (c.boundaryPoint y)).comp
          ((L.symm.toContinuousLinearEquiv : ChartSpace n →L[ℝ] Ambient (n + 1)).comp
            (graphDeriv (fderiv ℝ c.graph y)))) y :=
      hdiff.hasFDerivAt.comp y ((affineIsometryEquiv_hasFDerivAt_symm c.motion _).comp y (hasFDerivAt_graphPoint hγ))
    have h2 : HasFDerivAt (fun y' => signedDist Ω (c.boundaryPoint y'))
        (0 : Ambient n →L[ℝ] ℝ) y := by
      refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball.preimage c.continuous_boundaryPoint).mem_nhds hy] with y' hy'
      exact hf0 y' hy'
    have := congrArg (fun A : Ambient n →L[ℝ] ℝ => A v) (h1.unique h2)
    rw [key]
    simpa using this
  have hsnd : q.snd = -q.fst • ∇ c.graph y := snd_eq_of_forall_inner q hperp
  -- the normal component has the right sign
  have hfst : 0 ≤ q.fst := by
    set w₀ := graphPoint c.graph y with hw₀
    set e₁ : ChartSpace n := WithLp.toLp 2 ((1 : ℝ), (0 : Ambient n)) with he₁
    have hpath : HasDerivAt (fun t : ℝ => w₀ + t • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add w₀
    have hpath' : HasDerivAt (fun t : ℝ => c.motion.symm (w₀ + t • e₁)) (L.symm e₁) 0 := by
      have := (affineIsometryEquiv_hasFDerivAt_symm c.motion (w₀ + (0 : ℝ) • e₁)).comp_hasDerivAt (0 : ℝ) hpath
      exact this
    have hw0 : w₀ + (0 : ℝ) • e₁ = w₀ := by simp
    have hd' : HasFDerivAt (signedDist Ω) (fderiv ℝ (signedDist Ω) (c.boundaryPoint y))
        (c.motion.symm (w₀ + (0 : ℝ) • e₁)) := by
      rw [hw0]; exact hdiff.hasFDerivAt
    have hg := hd'.comp_hasDerivAt (0 : ℝ) hpath'
    have hslope := hg.tendsto_slope_zero_right
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        c.motion.symm (w₀ + t • e₁) ∈ Ω := by
      have hV : ∀ᶠ t in 𝓝 (0 : ℝ), w₀ + t • e₁ ∈ c.motion '' ball x₀ c.radius := by
        have hc : Continuous fun t : ℝ => w₀ + t • e₁ := by fun_prop
        refine (hc.continuousAt (x := 0)).eventually (c.isOpen_image_ball x₀ |>.mem_nhds ?_)
        simp only [zero_smul, add_zero]
        exact ⟨_, hy, c.motion_boundaryPoint y⟩
      filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with t ht ht0
      have habove : w₀ + t • e₁ ∈ graphRegion c.graph := by
        change c.graph (w₀ + t • e₁).snd < (w₀ + t • e₁).fst
        have ht' : (0 : ℝ) < t := ht0
        simp [hw₀, he₁, graphPoint, ht']
      have hmem : w₀ + t • e₁ ∈ c.motion '' (Ω ∩ ball x₀ c.radius) := by
        rw [hfit]; exact ⟨habove, ht⟩
      obtain ⟨z, hz, hzw⟩ := hmem
      rw [← hzw, c.motion.symm_apply_apply]
      exact hz.1
    have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 ≤ t⁻¹ • ((signedDist Ω ∘ fun s : ℝ => c.motion.symm (w₀ + s • e₁)) (0 + t) -
          (signedDist Ω ∘ fun s : ℝ => c.motion.symm (w₀ + s • e₁)) 0) := by
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
      have ht' : (0 : ℝ) < t := ht0
      have hdpos : 0 < signedDist Ω (c.motion.symm (w₀ + t • e₁)) :=
        (signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).2 (by simpa using ht)
      have hz : (signedDist Ω ∘ fun s : ℝ => c.motion.symm (w₀ + s • e₁)) 0 = 0 := by
        simp only [Function.comp, zero_smul, add_zero]
        exact hd0
      rw [hz, zero_add, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht'.le) hdpos.le
    have := ge_of_tendsto hslope hge
    have h1 : ⟪q, e₁⟫_ℝ = q.fst := by
      rw [WithLp.prod_inner_apply]
      simp [he₁]
    rw [← h1, key]
    simpa using this
  have hq' : q = -graphNormal c.graph y := eq_neg_graphNormal_of_norm_eq_one hqn hsnd hfst
  rw [c.outwardNormal_boundaryPoint, outerNormal]
  have : graphNormal c.graph y = -q := by rw [hq', neg_neg]
  rw [this, map_neg]
  rw [(L.symm_apply_apply p)]

/-- **The collar normal of a `C²` domain is an outward unit normal** in the Lipschitz-domain
sense: `-∇ signedDist` is Borel and, in every graph chart fitting `Ω`, equals the chart's normal
at almost every boundary point of the chart ball. -/
theorem C2Collar.isOutwardNormal_outerNormal (h : C2Collar Ω δ U) :
    IsOutwardNormal Ω (outerNormal Ω) := by
  refine ⟨(measurable_gradient (signedDist Ω)).neg, fun c x₀ hfit => ?_⟩
  rw [← ae_restrict_iff' measurableSet_ball, boundaryMeasure_restrict_ball_of_fits hfit,
    ae_restrict_iff' measurableSet_ball]
  have hemb : MeasurableEmbedding (fun y => c.motion.symm (graphPoint c.graph y)) :=
    c.motion.symm.toHomeomorph.measurableEmbedding.comp
      (measurableEmbedding_graphPoint c.continuous_graph)
  rw [hemb.ae_map_iff]
  refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [c.lipschitz.ae_differentiableAt] with y hγ hy
  exact h.outerNormal_boundaryPoint hfit hy hγ

end

end AnalysisBase.Domains
