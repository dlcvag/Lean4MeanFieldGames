/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceLocalized
import AnalysisBase.BoundedVariation.DeformationTraceSurjective
import AnalysisBase.BoundedVariation.DeformationTraceLinear

/-! # Continuity of the trace for strict convergence

Anzellotti and Giaquinta (1980), as stated for fields of bounded deformation by Temam and Strang,
*Functions of bounded deformation* (1980), Theorem 1.1: if `uₖ → v` in `L¹(Ω)` and
`|ε(uₖ)|(Ω) → |ε(v)|(Ω)`, then `γ uₖ → γ v` in `L¹(∂Ω)`.

The bound `exists_bdTrace_localized_bound` reduces `‖γ (uₖ - v)‖` to `|ε(uₖ - v)|(Ω_δ)` plus an `L¹`
error that tends to `0`, where `Ω_δ` is the part of `Ω` within `δ` of `∂Ω`. Superadditivity of
`|ε(u)|` on the disjoint open sets `Ω_δ` and `Ω ∖ closure Ω_δ`, strict convergence and lower
semicontinuity on the second give `limsup |ε(uₖ)|(Ω_δ) ≤ |ε(v)|(Ω) - |ε(v)|(Ω ∖ closure Ω_δ)`,
which is small for small `δ` (inner regularity, `exists_sub_deformationVariation_inner_le`).

* `eventually_deformationVariation_strip_le`: the limsup estimate on the strip.
* `bdTrace_tendsto_of_strict`: clause 6 of the trace theorem.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {Ω : Set (E d)}

/-- **The limsup estimate on the strip.** Under strict convergence, the total deformation of
`uₖ` on the part of `Ω` within `δ` of `∂Ω` is eventually at most
`|ε(v)|(Ω) - |ε(v)|(Ω ∖ closure Ω_δ)` plus any `η > 0`. -/
theorem eventually_deformationVariation_strip_le (hΩ : IsOpen Ω) {u : ℕ → E d → E d}
    {v : E d → E d} (hu : ∀ k, MemBD Ω (u k)) (hv : MemBD Ω v)
    (h1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (h2 : Tendsto (fun k => deformationVariation Ω (u k)) atTop (𝓝 (deformationVariation Ω v)))
    (δ : ℝ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ k in atTop, deformationVariation (Ω ∩ Metric.thickening δ (frontier Ω)) (u k) ≤
      (deformationVariation Ω v -
        deformationVariation (Ω \ Metric.cthickening δ (frontier Ω)) v) + η := by
  set A := Ω \ Metric.cthickening δ (frontier Ω) with hA
  set B := Ω ∩ Metric.thickening δ (frontier Ω) with hB
  have hAΩ : A ⊆ Ω := sdiff_subset
  have hBΩ : B ⊆ Ω := inter_subset_left
  have hAo : IsOpen A := hΩ.sdiff Metric.isClosed_cthickening
  have hAB : Disjoint A B := disjoint_left.2 fun x hxA hxB =>
    hxA.2 (Metric.thickening_subset_cthickening _ _ hxB.2)
  have hvfin : deformationVariation Ω v ≠ ⊤ := hv.2.ne
  have hAfin : deformationVariation A v ≠ ⊤ :=
    ne_top_of_le_ne_top hvfin (deformationVariation_mono hΩ.measurableSet hAΩ v)
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have e1 : ∀ᶠ k in atTop, deformationVariation Ω (u k) < deformationVariation Ω v + η / 2 :=
    h2.eventually (gt_mem_nhds (ENNReal.lt_add_right hvfin hη2.ne'))
  have hconvA : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict A)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => bot_le)
      (fun k => eLpNorm_mono_measure _ (Measure.restrict_mono hAΩ le_rfl))
  have hlsc := deformationVariation_lowerSemicontinuous hAo
    (fun k => (hu k).1.mono_measure (Measure.restrict_mono hAΩ le_rfl))
    (hv.1.mono_measure (Measure.restrict_mono hAΩ le_rfl)) hconvA
  have e2 : ∀ᶠ k in atTop,
      deformationVariation A v ≤ deformationVariation A (u k) + η / 2 := by
    by_cases h0 : deformationVariation A v ≤ η / 2
    · exact Eventually.of_forall fun k => h0.trans le_add_self
    · rw [not_le] at h0
      have hlt : deformationVariation A v - η / 2 < deformationVariation A v :=
        ENNReal.sub_lt_self hAfin (lt_of_le_of_lt bot_le h0).ne' hη2.ne'
      filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hlsc)] with k hk
      exact tsub_le_iff_right.1 hk.le
  filter_upwards [e1, e2] with k hk1 hk2
  have hsup := deformationVariation_add_le_of_disjoint hΩ.measurableSet (hu k).1 hAΩ hBΩ hAB
  have hAv : deformationVariation A v ≤ deformationVariation Ω v :=
    deformationVariation_mono hΩ.measurableSet hAΩ v
  have key : deformationVariation A v + deformationVariation B (u k) ≤
      deformationVariation A v + ((deformationVariation Ω v - deformationVariation A v) + η) := by
    rw [← add_assoc, add_tsub_cancel_of_le hAv]
    calc deformationVariation A v + deformationVariation B (u k)
        ≤ (deformationVariation A (u k) + η / 2) + deformationVariation B (u k) :=
          add_le_add hk2 le_rfl
      _ = (deformationVariation A (u k) + deformationVariation B (u k)) + η / 2 := by ring
      _ ≤ deformationVariation Ω (u k) + η / 2 := add_le_add hsup le_rfl
      _ ≤ (deformationVariation Ω v + η / 2) + η / 2 := add_le_add hk1.le le_rfl
      _ = deformationVariation Ω v + η := by rw [add_assoc, ENNReal.add_halves]
  exact (ENNReal.add_le_add_iff_left hAfin).1 key

section Main

variable {n : ℕ} {Ω : Set (E (n + 1))}

/-- **Continuity of the trace for strict convergence** (Anzellotti and Giaquinta 1980; Temam and
Strang 1980, Theorem 1.1): if `uₖ → v` in `L¹(Ω)` and `|ε(uₖ)|(Ω) → |ε(v)|(Ω)`, then
`γ uₖ → γ v` in `L¹(∂Ω)`. -/
theorem bdTrace_tendsto_of_strict (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {u : ℕ → E (n + 1) → E (n + 1)} {v : E (n + 1) → E (n + 1)}
    (hu : ∀ k, MemBD Ω (u k)) (hv : MemBD Ω v)
    (h1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (h2 : Tendsto (fun k => deformationVariation Ω (u k)) atTop (𝓝 (deformationVariation Ω v))) :
    Tendsto (fun k => eLpNorm (bdTrace Ω (u k) - bdTrace Ω v) 1 (Sobolev.boundaryMeasure Ω))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_bdTrace_localized_bound hΩ hb hL
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set c4 : ℝ≥0∞ := 4 * ((C : ℝ≥0∞) + 1) with hc4
  have hc40 : c4 ≠ 0 := by simp [hc4]
  have hc4t : c4 ≠ ⊤ := by simp [hc4, ENNReal.mul_eq_top]
  set θ : ℝ≥0∞ := ε / c4 with hθ
  have hθ0 : 0 < θ := ENNReal.div_pos hε.ne' hc4t
  have hCθ : (C : ℝ≥0∞) * (4 * θ) ≤ ε := by
    calc (C : ℝ≥0∞) * (4 * θ) = (4 * C) * θ := by ring
      _ ≤ c4 * θ := by
          rw [hc4]
          gcongr
          exact le_self_add
      _ = ε := by rw [hθ, mul_comm, ENNReal.div_mul_cancel hc40 hc4t]
  obtain ⟨δ, hδ, hm⟩ := exists_sub_deformationVariation_inner_le hΩ hv.2.ne hθ0
  obtain ⟨K, hK⟩ := hC δ hδ
  have e1 := eventually_deformationVariation_strip_le hΩ hu hv h1 h2 δ hθ0
  have e2 : ∀ᶠ k in atTop, (K : ℝ≥0∞) * eLpNorm (u k - v) 1 (volume.restrict Ω) < θ := by
    have := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hθ0)
  filter_upwards [e1, e2] with k hk1 hk2
  set A := Ω \ Metric.cthickening δ (frontier Ω) with hA
  set B := Ω ∩ Metric.thickening δ (frontier Ω) with hB
  have hAΩ : A ⊆ Ω := sdiff_subset
  have hBΩ : B ⊆ Ω := inter_subset_left
  have hAB : Disjoint A B := disjoint_left.2 fun x hxA hxB =>
    hxA.2 (Metric.thickening_subset_cthickening _ _ hxB.2)
  have hAfin : deformationVariation A v ≠ ⊤ :=
    ne_top_of_le_ne_top hv.2.ne (deformationVariation_mono hΩ.measurableSet hAΩ v)
  have hw := MemBD.sub' hΩ (hu k) hv
  have hae := bdTrace_sub hΩ hb hL (hu k) hv
  have hBv : deformationVariation B v ≤ deformationVariation Ω v - deformationVariation A v :=
    ENNReal.le_sub_of_add_le_left hAfin
      (deformationVariation_add_le_of_disjoint hΩ.measurableSet hv.1 hAΩ hBΩ hAB)
  have hsub := deformationVariation_sub_le
    ((hu k).1.mono_measure (Measure.restrict_mono hBΩ le_rfl))
    (hv.1.mono_measure (Measure.restrict_mono hBΩ le_rfl))
  have h3 : eLpNorm (bdTrace Ω (u k) - bdTrace Ω v) 1 (Sobolev.boundaryMeasure Ω) =
      eLpNorm (bdTrace Ω (fun x => u k x - v x)) 1 (Sobolev.boundaryMeasure Ω) :=
    (eLpNorm_congr_ae hae).symm
  rw [h3]
  refine (hK _ hw).trans ?_
  refine le_trans (mul_le_mul' le_rfl (?_ : _ ≤ 4 * θ)) hCθ
  have h4 : (K : ℝ≥0∞) * eLpNorm (fun x => u k x - v x) 1 (volume.restrict Ω) < θ := hk2
  calc (K : ℝ≥0∞) * eLpNorm (fun x => u k x - v x) 1 (volume.restrict Ω) +
        deformationVariation B (fun x => u k x - v x)
      ≤ θ + (deformationVariation B (u k) + deformationVariation B v) :=
        add_le_add h4.le hsub
    _ ≤ θ + (((deformationVariation Ω v - deformationVariation A v) + θ) +
          (deformationVariation Ω v - deformationVariation A v)) :=
        add_le_add le_rfl (add_le_add hk1 hBv)
    _ ≤ θ + ((θ + θ) + θ) :=
        add_le_add le_rfl (add_le_add (add_le_add hm le_rfl) hm)
    _ = 4 * θ := by ring

end Main

end

end AnalysisBase.BoundedVariation
