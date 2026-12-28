/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceVerticalLimit

/-!
# The trace along `α` is linear in `α`

Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1, steps (2) and
(3): the traces of `⟨α, u⟩` for different transversal `α` are the pairings `⟨α, γ⟩` of one vector.
Here is the linear-algebra part, which uses only the vertical definition of the trace
(`DeformationTraceVerticalLimit`): if `f = ∑ cᵢ Fᵢ`, where `f` and the `Fᵢ` satisfy the
hypotheses of Lemma 1.1 along possibly different transversal directions, then the traces, read in
the graph variable, satisfy `ĝ = ∑ cᵢ ĝᵢ` almost everywhere
(`TraceDataDir.graphTrace_ae_eq_sum`), because both are the weak limit of the vertical slice
averages.

* `integral_mul_sliceAvg_sum`: the slice averages are linear in `f`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
  {μ : SignedMeasure (ℝ × E d)}

/-- The slice averages are linear in the function. -/
theorem integral_mul_sliceAvg_sum {ι : Type*} [Fintype ι] (ha : Continuous a)
    {F : ι → ℝ × E d → ℝ} (hF : ∀ i, Integrable (F i)) (c : ι → ℝ) {ψ : E d → ℝ}
    (hψ : Continuous ψ) {B : ℝ} (hB : ∀ y, |ψ y| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∫ y, ψ y * sliceAvg a (fun p => ∑ i, c i * F i p) δ y =
      ∑ i, c i * ∫ y, ψ y * sliceAvg a (F i) δ y := by
  have hχ'b : ∀ t, |deriv (traceRamp δ) t| ≤ traceConst / δ := fun t =>
    abs_deriv_traceRamp_le t hδ
  have hbd : ∀ᵐ y : E d ∂volume, ‖ψ y‖ ≤ B := Eventually.of_forall fun y => by simpa using hB y
  have hint : ∀ i, Integrable (fun y => ψ y * sliceAvg a (F i) δ y) := fun i =>
    (integrable_sliceInt ha (hF i) (contDiff_traceRamp (δ := δ)) hχ'b).bdd_mul
      hψ.aestronglyMeasurable hbd
  have hslice : ∀ᵐ y : E d, ∀ i, Integrable (fun t => F i (a y + t, y) * deriv (traceRamp δ) t)
      := by
    rw [ae_all_iff]
    exact fun i => ae_integrable_slice_deriv ha (hF i) (contDiff_traceRamp (δ := δ)) hχ'b
  have hpt : ∀ᵐ y : E d, sliceAvg a (fun p => ∑ i, c i * F i p) δ y =
      ∑ i, c i * sliceAvg a (F i) δ y := by
    filter_upwards [hslice] with y hy
    unfold sliceAvg sliceInt
    have e : ∀ t, (∑ i, c i * F i (a y + t, y)) * deriv (traceRamp δ) t =
        ∑ i, c i * (F i (a y + t, y) * deriv (traceRamp δ) t) := fun t => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ (fun i _ => (hy i).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  calc ∫ y, ψ y * sliceAvg a (fun p => ∑ i, c i * F i p) δ y
      = ∫ y, ∑ i, c i * (ψ y * sliceAvg a (F i) δ y) := by
        refine integral_congr_ae ?_
        filter_upwards [hpt] with y hy
        rw [hy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, c i * ∫ y, ψ y * sliceAvg a (F i) δ y := by
        rw [integral_finsetSum _ (fun i _ => (hint i).const_mul (c i))]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- **Linearity of the trace in the direction.** If `f = ∑ cᵢ Fᵢ`, with `f` and `Fᵢ` satisfying the
hypotheses of Lemma 1.1 along the directions `α` and `αᵢ`, with traces `g` and `gᵢ`, then the traces
in the graph variable satisfy `ĝ = ∑ cᵢ ĝᵢ` almost everywhere. -/
theorem TraceDataDir.graphTrace_ae_eq_sum {ι : Type*} [Fintype ι] {α' : ι → ℝ × E d}
    {F : ι → ℝ × E d → ℝ} {μ' : ι → SignedMeasure (ℝ × E d)}
    (h' : ∀ i, TraceDataDir C (α' i) a (F i) (μ' i)) {g' : ι → E d → ℝ}
    (hg' : ∀ i, IsDirTrace (h' i) (g' i)) (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) (c : ι → ℝ) (hf : ∀ p, f p = ∑ i, c i * F i p) :
    graphTrace a α g =ᵐ[volume] fun y => ∑ i, c i * graphTrace a (α' i) (g' i) y := by
  have ha := h.lipschitz.continuous
  have hfe : f = fun p => ∑ i, c i * F i p := funext hf
  have hint : ∀ i, Integrable (graphTrace a (α' i) (g' i)) := fun i =>
    (h' i).integrable_graphTrace' (hg' i)
  have hgi := h.integrable_graphTrace' hg
  have hsum : Integrable (fun y => ∑ i, c i * graphTrace a (α' i) (g' i) y) :=
    integrable_finsetSum _ fun i _ => (hint i).const_mul (c i)
  refine ae_eq_of_integral_contDiff_smul_eq hgi.locallyIntegrable hsum.locallyIntegrable ?_
  intro ψ hψ hψc
  have hψcont := hψ.continuous
  obtain ⟨B, hB⟩ := hψcont.norm.bounded_above_of_compact_support hψc.norm
  have hBψ : ∀ y, |ψ y| ≤ B := fun y => by simpa using hB y
  have hbd : ∀ᵐ y : E d ∂volume, ‖ψ y‖ ≤ B := Eventually.of_forall fun y => by simpa using hBψ y
  have t1 := h.tendsto_integral_mul_sliceAvg hg hψcont hψc
  have t2 : Tendsto (fun δ => ∑ i, c i * ∫ y, ψ y * sliceAvg a (F i) δ y) (𝓝[>] 0)
      (𝓝 (∑ i, c i * ∫ y, ψ y * graphTrace a (α' i) (g' i) y)) :=
    tendsto_finsetSum _ fun i _ =>
      ((h' i).tendsto_integral_mul_sliceAvg (hg' i) hψcont hψc).const_mul (c i)
  have heq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ y, ψ y * sliceAvg a f δ y =
      ∑ i, c i * ∫ y, ψ y * sliceAvg a (F i) δ y := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [hfe]
    exact integral_mul_sliceAvg_sum ha (fun i => (h' i).integrable) c hψcont hBψ hδ
  have hlim := tendsto_nhds_unique (t1.congr' heq) t2
  simp only [smul_eq_mul]
  rw [hlim]
  have hψint : ∀ i, Integrable (fun y => ψ y * graphTrace a (α' i) (g' i) y) := fun i =>
    (hint i).bdd_mul hψcont.aestronglyMeasurable hbd
  have : ∀ y, ψ y * ∑ i, c i * graphTrace a (α' i) (g' i) y =
      ∑ i, c i * (ψ y * graphTrace a (α' i) (g' i) y) := fun y => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [this]
  rw [integral_finsetSum _ (fun i _ => (hψint i).const_mul (c i))]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm

end

end AnalysisBase.BoundedVariation
