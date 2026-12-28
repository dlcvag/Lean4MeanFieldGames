/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceChart
import AnalysisBase.BoundedVariation.DeformationTraceCutoff

/-! # Lemma 1.1 for a field of bounded deformation near a boundary point

The reduced case of `DeformationTraceChart` assumes that `Ω` is exactly the region above the graph
in the chart and that `u` vanishes off a ball. Here `Ω` is an open set with a Lipschitz chart `c`
fitting at `x₀` (`LipschitzChart.Fits`), `u` has symmetric gradient `ε` on `Ω`, and `χ` is smooth
with compact support in the ball of the chart. By the product rule of `DeformationTraceCutoff`,
`χ u` has symmetric gradient `cutoffStrain Ω χ u ε` on the region `chartRegion c` above the graph,
which agrees with `Ω` on the ball; so the reduced case applies to `χ u` (Temam and Strang,
*Functions of bounded deformation* (1980), step (1) of the proof of Theorem 1.1, localized by a
cutoff).

* `chartRegion c`: the region above the graph, in ambient coordinates.
* `LipschitzChart.Fits.inter_ball`: `Ω` and `chartRegion c` agree on the ball.
* `HasBDDerivative.traceDataDir_local`: the hypotheses of Lemma 1.1 for `⟨α, χ u⟩`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

/-- The region above the graph of the chart `c`, in ambient coordinates. -/
def chartRegion (c : LipschitzChart n) : Set (E (n + 1)) :=
  (chartEquiv c).symm ⁻¹' aboveGraph c.graph

theorem isOpen_chartRegion (c : LipschitzChart n) : IsOpen (chartRegion c) :=
  (isOpen_aboveGraph c.lipschitz.continuous).preimage
    (contDiff_chartEquiv_symm c (k := 0)).continuous

theorem chartEquiv_preimage_chartRegion (c : LipschitzChart n) :
    chartEquiv c ⁻¹' chartRegion c = aboveGraph c.graph := by
  ext p
  simp [chartRegion]

/-- If the chart `c` fits `Ω` at `x₀`, then `Ω` and the region above the graph agree on the ball
of the chart. -/
theorem LipschitzChart.Fits.inter_ball {c : LipschitzChart n} {Ω : Set (E (n + 1))}
    {x₀ : E (n + 1)} (h : c.Fits Ω x₀) :
    Ω ∩ ball x₀ c.radius = chartRegion c ∩ ball x₀ c.radius := by
  have key : ∀ x : E (n + 1), x ∈ chartRegion c ↔ c.motion x ∈ graphRegion c.graph := fun x =>
    Iff.rfl
  ext x
  constructor
  · rintro ⟨hxΩ, hxb⟩
    have h1 : c.motion x ∈ c.motion '' (Ω ∩ ball x₀ c.radius) := mem_image_of_mem _ ⟨hxΩ, hxb⟩
    rw [h] at h1
    exact ⟨(key x).2 h1.1, hxb⟩
  · rintro ⟨hxR, hxb⟩
    have h1 : c.motion x ∈ graphRegion c.graph ∩ c.motion '' ball x₀ c.radius :=
      ⟨(key x).1 hxR, mem_image_of_mem _ hxb⟩
    rw [← h] at h1
    obtain ⟨x', hx', hxx'⟩ := h1
    have : x' = x := c.motion.injective hxx'
    rw [this] at hx'
    exact hx'

/-- **The hypotheses of Lemma 1.1 for a cutoff field near a boundary point.** Let `Ω` be open, the
chart `c` fit `Ω` at `x₀`, `u` have symmetric gradient `ε` on `Ω`, and `χ` be smooth with compact
support in the ball of the chart. Then for every transversal chart direction `α`, the function
`⟨α, χ u⟩` (extended by zero below the graph) and the measure `αᵀ ε(χ u) α`, transported to chart
coordinates, satisfy `TraceDataDir`. -/
theorem HasBDDerivative.traceDataDir_local (c : LipschitzChart n) {Ω : Set (E (n + 1))}
    {x₀ : E (n + 1)} (hΩ : IsOpen Ω) (hfit : c.Fits Ω x₀) {u : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))} (hε : HasBDDerivative Ω u ε)
    {χ : E (n + 1) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχB : tsupport χ ⊆ ball x₀ c.radius) {α : ℝ × E n} (hα : 0 < α.1)
    (htrans : c.lip * ‖dirSlope α‖₊ < 1) :
    TraceDataDir c.lip α c.graph
      ((aboveGraph c.graph).indicator fun p =>
        ⟪chartVec c α, χ (chartEquiv c p) • u (chartEquiv c p)⟫)
      ((directionalMeasure (cutoffStrain Ω χ u ε) (chartVec c α)).map (chartEquiv c).symm) := by
  have hcut := hε.cutoff hΩ (isOpen_chartRegion c) (LipschitzChart.Fits.inter_ball hfit) hχ hχc hχB
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : E (n + 1))
  have hu0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → χ x • u x = 0 := by
    refine ⟨R, fun x hx => ?_⟩
    have : χ x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have := hR h
      rw [mem_closedBall_zero_iff] at this
      exact absurd this (not_le.2 hx)
    rw [this, zero_smul]
  exact HasBDDerivative.traceDataDir c hcut (isOpen_chartRegion c)
    (chartEquiv_preimage_chartRegion c) hu0 hα htrans

end

end AnalysisBase.BoundedVariation
