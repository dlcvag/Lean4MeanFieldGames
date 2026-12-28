/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceBound
import AnalysisBase.BoundedVariation.DeformationTraceContinuous

/-! # The trace of a field continuous up to the boundary is its boundary value

Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1, (1.5): if `u` is
continuous on the closure of `Ω`, its trace is `u`. In a chart, the trace of `⟨α, U⟩` along `α` is
the boundary value of `⟨α, U⟩` (`TraceDataDir.trace_ae_eq_of_continuousOn`) for each of the `n + 1`
directions of `dirBasis`, so the vector trace `γ` is `U` on the graph.

* `TraceDataDir.ae_comp_sheetBack`: almost-everywhere statements pass to the graph variable.
* `HasBDDerivative.chartTrace_ae_eq_of_continuousOn`: `γ = U` on the graph almost everywhere.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

section Sheet

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
  {μ : SignedMeasure (ℝ × E d)}

/-- An almost-everywhere statement about the tilted base holds almost everywhere in the graph
variable: the change of variable has a positive density. -/
theorem TraceDataDir.ae_comp_sheetBack (h : TraceDataDir C α a f μ) {P : E d → Prop}
    (hP : ∀ᵐ y' ∂(volume : Measure (E d)), P y') :
    ∀ᵐ y ∂(volume : Measure (E d)), P (sheetBack a α y) := by
  have hemb : MeasurableEmbedding (sheetBase h.lipschitz h.transversal) :=
    (sheetHomeo h.lipschitz h.transversal).measurableEmbedding
  have h1 : ∀ᵐ y ∂((volume : Measure (E d)).map (sheetBase h.lipschitz h.transversal)),
      P (sheetBack a α y) := by
    rw [hemb.ae_map_iff]
    filter_upwards [hP] with y' hy'
    rwa [sheetBack_sheetBase]
  rw [map_sheetBase h.lipschitz h.transversal h.pos,
    ae_withDensity_iff (measurable_sheetDensity a α)] at h1
  filter_upwards [h1] with y hy
  refine hy ?_
  have hw : 0 < graphWeight a α y :=
    lt_of_lt_of_le (sub_pos.2 (transversal_norm_lt h.pos h.transversal))
      (graphWeight_ge h.lipschitz y)
  unfold sheetDensity
  exact (ENNReal.ofReal_pos.2 (div_pos hw h.pos)).ne'

/-- The closed region on or above a graph is in the closure of the open region above it. -/
theorem mem_closure_aboveGraph {p : ℝ × E d} (hp : a p.2 ≤ p.1) : p ∈ closure (aboveGraph a) := by
  have hcont : Continuous fun t : ℝ => (p.1 + t, p.2) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => (p.1 + t, p.2)) (𝓝[>] 0) (𝓝 p) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : (0 : ℝ) < t := ht
  change a p.2 < p.1 + t
  linarith

end Sheet

section Chart

variable {n : ℕ} {c : LipschitzChart n} {U : E (n + 1) → E (n + 1)}
  {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}

/-- **The vector trace of a field continuous up to the graph is the field** (1.5), in a chart. -/
theorem HasBDDerivative.chartTrace_ae_eq_of_continuousOn
    (hε : HasBDDerivative (chartRegion c) U ε) (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0)
    {γ : E n → E (n + 1)} (hγ : IsChartTrace c hε hU0 γ)
    (hcont : ContinuousOn U (closure (chartRegion c))) :
    ∀ᵐ y ∂(volume : Measure (E n)), γ y = U (chartEquiv c (c.graph y, y)) := by
  have hadm := dirBasis_adm c
  have hm : ∀ m, ∀ᵐ y ∂(volume : Measure (E n)), ⟪chartVec c (dirBasis c m), γ y⟫ =
      ⟪chartVec c (dirBasis c m), U (chartEquiv c (c.graph y, y))⟫ := by
    intro m
    set α := dirBasis c m with hα
    have h := hε.traceDataDir' hU0 (hadm m).1 (hadm m).2
    obtain ⟨g, hg⟩ := h.exists_trace
    set F : ℝ × E n → ℝ := fun p => ⟪chartVec c α, U (chartEquiv c p)⟫ with hF
    have hFc : ContinuousOn F {p | c.graph p.2 ≤ p.1} := by
      have hmaps : MapsTo (chartEquiv c) {p | c.graph p.2 ≤ p.1} (closure (chartRegion c)) := by
        intro p hp
        have h1 : chartEquiv c p ∈ closure (chartEquiv c '' aboveGraph c.graph) :=
          image_closure_subset_closure_image (chartHomeo c).continuous
            ⟨p, mem_closure_aboveGraph hp, rfl⟩
        have h2 : chartEquiv c '' aboveGraph c.graph = chartRegion c := by
          rw [← chartEquiv_preimage_chartRegion c]
          exact image_preimage_eq _ (chartEquiv c).surjective
        rwa [h2] at h1
      exact (continuous_const.inner continuous_id).comp_continuousOn
        (hcont.comp (chartHomeo c).continuous.continuousOn hmaps)
    have hF0 : ∃ M, ∀ p : ℝ × E n, M < ‖p‖ → F p = 0 := by
      obtain ⟨M, hM⟩ := hU0
      refine ⟨M + ‖chartEquiv c 0‖, fun p hp => ?_⟩
      have h1 := norm_le_norm_toLp p
      have h2 : ‖WithLp.toLp 2 p‖ ≤ ‖chartEquiv c p‖ + ‖chartEquiv c 0‖ := by
        have : chartEquiv c p - chartEquiv c 0 =
            c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 p) := by
          rw [chartEquiv_eq, chartEquiv_eq]
          simp
        calc ‖WithLp.toLp 2 p‖ = ‖chartEquiv c p - chartEquiv c 0‖ := by
              rw [this]; simp
          _ ≤ ‖chartEquiv c p‖ + ‖chartEquiv c 0‖ := norm_sub_le _ _
      have : M < ‖chartEquiv c p‖ := by linarith
      simp [hF, hM _ this]
    have hfF : ∀ p : ℝ × E n, c.graph p.2 < p.1 → chartScalar c U α p = F p := fun p hp => by
      simp only [chartScalar, hF]
      rw [indicator_of_mem (show p ∈ aboveGraph c.graph from hp)]
    have h3 := h.trace_ae_eq_of_continuousOn hg hFc hF0 hfF
    have h4 := h.ae_comp_sheetBack h3
    have h5 := hγ α (hadm m).1 (hadm m).2 g hg
    filter_upwards [h4, h5] with y hy4 hy5
    rw [← hy5]
    unfold graphTrace
    rw [hy4, h.sheetPoint_eq, sheetBase_sheetBack]
  filter_upwards [ae_all_iff.2 hm] with y hy
  have := eq_zero_of_inner_dirBasis c (v := γ y - U (chartEquiv c (c.graph y, y))) fun m => by
    rw [inner_sub_right, hy m, sub_self]
  exact sub_eq_zero.1 this

end Chart

end

end AnalysisBase.BoundedVariation
