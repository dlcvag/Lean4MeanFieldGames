/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Sobolev.LipschitzTraceTheorems
import AnalysisBase.Sobolev.LipschitzTraceCalculus
import AnalysisBase.Domains.LipschitzGaussGreen

/-!
# Brezis, Theorem 9.17: functions continuous up to the boundary and `W^{1,p}_0`

Let `Ω ⊆ ℝ^(n+1)` be a bounded open set with Lipschitz boundary and `1 ≤ p < ∞`. For
`u ∈ W^{1,p}(Ω)` that agrees almost everywhere with a function `f` continuous on `closure Ω`:

* `mem_w1p0Submodule_of_forall_frontier_eq_zero`: if `f = 0` on the boundary, then
  `u ∈ W^{1,p}_0(Ω)` (Brezis's (i) ⇒ (ii)), for every bounded open `Ω`, with no boundary
  regularity, from TauCeti through the interface,
* `ae_boundaryMeasure_eq_zero_of_mem_w1p0Submodule`: if `u ∈ W^{1,p}_0(Ω)`, then `f = 0` at
  surface-almost every boundary point,
* `boundaryMeasure_ball_pos`: every ball centred on the boundary has positive surface measure,
* `eq_zero_of_mem_w1p0Submodule`: if `u ∈ W^{1,p}_0(Ω)`, then `f = 0` at every boundary point
  (Brezis's (ii) ⇒ (i)),
* `mem_w1p0Submodule_iff_forall_frontier_eq_zero`: the equivalence.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Brezis, Theorem 9.17, (i) ⇒ (ii).** A function of `W^{1,p}(Ω)` that is continuous on
`closure Ω` and vanishes on the boundary lies in `W^{1,p}_0(Ω)` (`1 ≤ p < ∞`). -/
theorem mem_w1p0Submodule_of_forall_frontier_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hp : p ≠ ⊤)
    (u : W1p volume Ω p) {f : Ambient (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))))
    (huf : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f)
    (h0 : ∀ z ∈ frontier (Ω : Set (Ambient (n + 1))), f z = 0) :
    u ∈ w1p0Submodule volume Ω p := by
  exact w1p_mem_w1p0Submodule_of_continuousOn_closure hp hb hf h0 huf

/-- **Brezis, Theorem 9.17, (ii) ⇒ (i), almost everywhere.** If `u ∈ W^{1,p}_0(Ω)` agrees almost
everywhere with `f`, continuous on `closure Ω`, then `f = 0` at `σ`-almost every boundary point.
Pointwise vanishing on all of `∂Ω` follows from `boundaryMeasure_ball_pos`. -/
theorem ae_boundaryMeasure_eq_zero_of_mem_w1p0Submodule
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) (hu : u ∈ w1p0Submodule volume Ω p) {f : Ambient (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))))
    (huf : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), f z = 0 := by
  have hT := isBoundaryTrace_lipschitzTrace hb hΩ hp
  have h0 := (IsBoundaryTrace.mem_w1p0Submodule_iff hb hΩ hp hT u).1 hu
  have h1 := lipschitzTrace_ae_eq_of_continuousOn hb hΩ hp u hf huf
  filter_upwards [h1, Lp.coeFn_zero ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))]
    with z hz1 hz3
  rw [← hz1, h0, hz3]
  rfl

open Metric Set in
/-- A boundary point lies on the graph of a chart that fits there. -/
theorem exists_graphPoint_eq_of_mem_frontier {c : LipschitzChart n}
    {z : Ambient (n + 1)} (hc : c.Fits (Ω : Set (Ambient (n + 1))) z)
    (hz : z ∈ frontier (Ω : Set (Ambient (n + 1)))) :
    ∃ y, c.motion.symm (graphPoint c.graph y) = z := by
  have hzΩ : z ∉ (Ω : Set (Ambient (n + 1))) := by
    rw [frontier, Ω.isOpen.interior_eq] at hz
    exact hz.2
  have hzb : z ∈ ball z c.radius := mem_ball_self c.radius_pos
  set w := c.motion z with hw
  have hlt : ¬ c.graph w.snd < w.fst := fun hlt => by
    have h1 : w ∈ graphRegion c.graph ∩ c.motion '' ball z c.radius :=
      ⟨hlt, z, hzb, rfl⟩
    rw [← hc] at h1
    obtain ⟨q, ⟨hqΩ, -⟩, hq⟩ := h1
    exact hzΩ (c.motion.injective hq ▸ hqΩ)
  have hgt : ¬ w.fst < c.graph w.snd := fun hgt => by
    have hS : IsOpen {q : ChartSpace n | q.fst < c.graph q.snd} :=
      isOpen_lt (WithLp.continuous_fst 2 ℝ (Ambient n)) (c.lipschitz.continuous.comp
        (WithLp.continuous_snd 2 ℝ (Ambient n)))
    have hT : IsOpen (c.motion ⁻¹' {q : ChartSpace n | q.fst < c.graph q.snd} ∩
        ball z c.radius) := (hS.preimage c.motion.continuous).inter isOpen_ball
    have hzT : z ∈ c.motion ⁻¹' {q : ChartSpace n | q.fst < c.graph q.snd} ∩ ball z c.radius :=
      ⟨hgt, hzb⟩
    have hdis : Disjoint (c.motion ⁻¹' {q : ChartSpace n | q.fst < c.graph q.snd} ∩
        ball z c.radius) (Ω : Set (Ambient (n + 1))) := by
      refine Set.disjoint_left.2 fun q hqT hqΩ => ?_
      have h1 : c.motion q ∈ graphRegion c.graph ∩ c.motion '' ball z c.radius := by
        rw [← hc]
        exact ⟨q, ⟨hqΩ, hqT.2⟩, rfl⟩
      have h2 : c.graph (c.motion q).snd < (c.motion q).fst := h1.1
      have h3 : (c.motion q).fst < c.graph (c.motion q).snd := hqT.1
      exact lt_asymm h2 h3
    exact (mem_closure_iff.1 hz.1 _ hT hzT).elim fun q hq =>
      Set.disjoint_left.1 hdis hq.1 hq.2
  refine ⟨w.snd, ?_⟩
  have : graphPoint c.graph w.snd = w := by
    have h := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
    exact (WithLp.ofLp_injective 2) (Prod.ext h rfl)
  rw [this, hw]
  exact c.motion.symm_apply_apply z

open Metric Set in
/-- **The surface measure of a ball centred on the boundary is positive.** -/
theorem boundaryMeasure_ball_pos
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {z : Ambient (n + 1)} (hz : z ∈ frontier (Ω : Set (Ambient (n + 1)))) {r : ℝ} (hr : 0 < r) :
    0 < boundaryMeasure (Ω : Set (Ambient (n + 1))) (ball z r) := by
  obtain ⟨c, hc⟩ := hΩ z hz
  obtain ⟨y₀, hy₀⟩ := exists_graphPoint_eq_of_mem_frontier hc hz
  have hX : Continuous fun y => c.motion.symm (graphPoint c.graph y) :=
    c.motion.symm.continuous.comp (continuous_graphPoint c.lipschitz.continuous)
  set B := ball z (min r c.radius)
  have hB : B ⊆ ball z r := ball_subset_ball (min_le_left _ _)
  have hBr : B ⊆ ball z c.radius := ball_subset_ball (min_le_right _ _)
  have hopen : IsOpen ((fun y => c.motion.symm (graphPoint c.graph y)) ⁻¹' B) :=
    isOpen_ball.preimage hX
  have hy₀B : y₀ ∈ (fun y => c.motion.symm (graphPoint c.graph y)) ⁻¹' B := by
    change c.motion.symm (graphPoint c.graph y₀) ∈ B
    rw [hy₀]; exact mem_ball_self (lt_min hr c.radius_pos)
  have hmeas : MeasurableSet B := measurableSet_ball
  have h1 : (boundaryMeasure (Ω : Set (Ambient (n + 1)))) B =
      ((volume.withDensity fun y => ENNReal.ofReal (areaFactor c.graph y)).map
        fun y => c.motion.symm (graphPoint c.graph y)) B := by
    have := congrArg (fun m : Measure (Ambient (n + 1)) => m B)
      (boundaryMeasure_restrict_ball_of_fits hc)
    simp only [Measure.restrict_apply hmeas, inter_eq_left.2 hBr] at this
    exact this
  have h2 : 0 < ((volume.withDensity fun y => ENNReal.ofReal (areaFactor c.graph y)).map
        fun y => c.motion.symm (graphPoint c.graph y)) B := by
    rw [Measure.map_apply hX.measurable hmeas, withDensity_apply _ (hX.measurable hmeas)]
    have hpos := hopen.measure_pos volume ⟨y₀, hy₀B⟩
    refine lt_of_lt_of_le hpos ?_
    rw [← setLIntegral_one]
    refine setLIntegral_mono' (hX.measurable hmeas) fun y _ => ?_
    simpa using ENNReal.ofReal_le_ofReal (one_le_areaFactor c.graph y)
  calc (0 : ℝ≥0∞) < _ := h1 ▸ h2
    _ ≤ _ := measure_mono hB

open Metric Set in
/-- **Brezis, Theorem 9.17, (ii) ⇒ (i).** If `u ∈ W^{1,p}_0(Ω)` agrees almost everywhere with a
function `f` continuous on `closure Ω`, then `f = 0` on the boundary (`1 ≤ p < ∞`). -/
theorem eq_zero_of_mem_w1p0Submodule
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) (hu : u ∈ w1p0Submodule volume Ω p) {f : Ambient (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))))
    (huf : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f)
    {z : Ambient (n + 1)} (hz : z ∈ frontier (Ω : Set (Ambient (n + 1)))) : f z = 0 := by
  by_contra hne
  have hev : ∀ᶠ w in nhdsWithin z (closure (Ω : Set (Ambient (n + 1)))), f w ≠ 0 :=
    (hf z (frontier_subset_closure hz)).eventually_ne hne
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have h0 := ae_boundaryMeasure_eq_zero_of_mem_w1p0Submodule hb hΩ hp u hu hf huf
  have hnull : boundaryMeasure (Ω : Set (Ambient (n + 1))) {w | ¬ f w = 0} = 0 := ae_iff.1 h0
  have hpos := boundaryMeasure_ball_pos hΩ hz hr
  have h1 : boundaryMeasure (Ω : Set (Ambient (n + 1))) (ball z r) =
      boundaryMeasure (Ω : Set (Ambient (n + 1))) (ball z r ∩ frontier (Ω : Set (Ambient (n + 1))))
          := by
    simp only [boundaryMeasure, Measure.restrict_apply measurableSet_ball,
      Measure.restrict_apply (measurableSet_ball.inter isClosed_frontier.measurableSet),
      inter_assoc, inter_self]
  rw [h1] at hpos
  refine hpos.ne' (measure_mono_null (fun w hw => ?_) hnull)
  exact hsub ⟨hw.1, frontier_subset_closure hw.2⟩

/-- **Brezis, Theorem 9.17.** Let `Ω` be a bounded open set with Lipschitz boundary, `1 ≤ p < ∞`
and `u ∈ W^{1,p}(Ω)` equal almost everywhere to a function `f` continuous on `closure Ω`. Then
`u ∈ W^{1,p}_0(Ω)` if and only if `f = 0` on the boundary of `Ω`. -/
theorem mem_w1p0Submodule_iff_forall_frontier_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (u : W1p volume Ω p) {f : Ambient (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))))
    (huf : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f) :
    u ∈ w1p0Submodule volume Ω p ↔ ∀ z ∈ frontier (Ω : Set (Ambient (n + 1))), f z = 0 :=
  ⟨fun hu _ hz => eq_zero_of_mem_w1p0Submodule hb hΩ hp u hu hf huf hz,
    mem_w1p0Submodule_of_forall_frontier_eq_zero hb hp u hf huf⟩

end AnalysisBase.Sobolev
