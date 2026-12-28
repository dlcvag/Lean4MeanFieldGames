/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.WeakClosure

/-!
# Weak Lower Semicontinuity of Convex Integral Functionals

This module proves that for a nonnegative convex integrand `f : E → ℝ` on a finite-dimensional
real normed space `E` and an almost everywhere nonnegative measurable weight `θ : α → ℝ`, the
weighted integral functional
`u ↦ ∫⁻ x, ENNReal.ofReal (θ x * f (u x)) ∂μ`
is sequentially weakly lower semicontinuous on `Lp E p μ` (`1 ≤ p ≤ ∞`).

## Main results

* `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto`: weak lower semicontinuity of
  weighted convex integrals in `Lp E p μ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

/-- Helper: for continuous `f`, a.e. strongly measurable `θ`, and `v : Lp E p μ`, the integrand
`x ↦ ENNReal.ofReal (θ x * f (v x))` is a.e. measurable. -/
private theorem aemeasurable_ofReal_mul_comp {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} (hf_cont : Continuous f)
    {θ : α → ℝ} (hθ : AEStronglyMeasurable θ μ) {p : ℝ≥0∞} (v : Lp E p μ) :
    AEMeasurable (fun x => ENNReal.ofReal (θ x * f (v x))) μ := by
  have hfv : AEStronglyMeasurable (fun x => f (v x)) μ :=
    hf_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  exact (hθ.mul hfv).aemeasurable.ennreal_ofReal

/-- Helper: sublevel sets of the weighted convex integral functional on `Lp E p μ` are convex. -/
private theorem convex_sublevel_lintegral {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hf0 : ∀ v, 0 ≤ f v)
    {θ : α → ℝ} (hθ : AEStronglyMeasurable θ μ) (hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)
    {p : ℝ≥0∞} (c : ℝ≥0∞) :
    Convex ℝ {v : Lp E p μ | (∫⁻ x, ENNReal.ofReal (θ x * f (v x)) ∂μ) ≤ c} := by
  intro v hv w hw a b ha hb hab
  simp only [mem_ofPred_eq] at hv hw ⊢
  have h_ae_comb : ∀ᵐ x ∂μ, (a • v + b • w : Lp E p μ) x = a • v x + b • w x :=
    (Lp.coeFn_add (a • v) (b • w)).trans
      (EventuallyEq.add (Lp.coeFn_smul a v) (Lp.coeFn_smul b w))
  have h_ae_le : ∀ᵐ x ∂μ,
      ENNReal.ofReal (θ x * f ((a • v + b • w : Lp E p μ) x)) ≤
        ENNReal.ofReal a * ENNReal.ofReal (θ x * f (v x)) +
          ENNReal.ofReal b * ENNReal.ofReal (θ x * f (w x)) := by
    filter_upwards [h_ae_comb, hθ0] with x hx_comb hx_θ
    rw [hx_comb]
    have hf_conv : f (a • v x + b • w x) ≤ a * f (v x) + b * f (w x) := by
      simpa [smul_eq_mul] using hf.2 trivial trivial ha hb hab
    have h_mul_le :
        θ x * f (a • v x + b • w x) ≤ a * (θ x * f (v x)) + b * (θ x * f (w x)) := by
      calc
        θ x * f (a • v x + b • w x) ≤ θ x * (a * f (v x) + b * f (w x)) :=
          mul_le_mul_of_nonneg_left hf_conv hx_θ
        _ = a * (θ x * f (v x)) + b * (θ x * f (w x)) := by ring
    have ha_term : 0 ≤ a * (θ x * f (v x)) :=
      mul_nonneg ha (mul_nonneg hx_θ (hf0 (v x)))
    have hb_term : 0 ≤ b * (θ x * f (w x)) :=
      mul_nonneg hb (mul_nonneg hx_θ (hf0 (w x)))
    calc
      ENNReal.ofReal (θ x * f (a • v x + b • w x)) ≤
          ENNReal.ofReal (a * (θ x * f (v x)) + b * (θ x * f (w x))) :=
        ENNReal.ofReal_le_ofReal h_mul_le
      _ = ENNReal.ofReal (a * (θ x * f (v x))) + ENNReal.ofReal (b * (θ x * f (w x))) :=
        ENNReal.ofReal_add ha_term hb_term
      _ = ENNReal.ofReal a * ENNReal.ofReal (θ x * f (v x)) +
            ENNReal.ofReal b * ENNReal.ofReal (θ x * f (w x)) := by
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have h_meas_v := aemeasurable_ofReal_mul_comp hf_cont hθ v
  have h_meas_w := aemeasurable_ofReal_mul_comp hf_cont hθ w
  calc
    (∫⁻ x, ENNReal.ofReal (θ x * f ((a • v + b • w : Lp E p μ) x)) ∂μ) ≤
        ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (θ x * f (v x)) +
          ENNReal.ofReal b * ENNReal.ofReal (θ x * f (w x))) ∂μ :=
      lintegral_mono_ae h_ae_le
    _ = (∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (θ x * f (v x)) ∂μ) +
          ∫⁻ x, ENNReal.ofReal b * ENNReal.ofReal (θ x * f (w x)) ∂μ :=
      lintegral_add_left' (h_meas_v.const_mul _) _
    _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (θ x * f (v x)) ∂μ) +
          ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (θ x * f (w x)) ∂μ := by
      rw [lintegral_const_mul'' _ h_meas_v, lintegral_const_mul'' _ h_meas_w]
    _ ≤ ENNReal.ofReal a * c + ENNReal.ofReal b * c := by gcongr
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * c := (add_mul _ _ _).symm
    _ = ENNReal.ofReal (a + b) * c := by rw [← ENNReal.ofReal_add ha hb]
    _ = c := by rw [hab, ENNReal.ofReal_one, one_mul]

/-- Helper: sublevel sets of the weighted convex integral functional on `Lp E p μ` are closed in
the norm topology. -/
private theorem isClosed_sublevel_lintegral {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} (hf_cont : Continuous f)
    {θ : α → ℝ} (hθ : AEStronglyMeasurable θ μ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ≥0∞) :
    IsClosed {v : Lp E p μ | (∫⁻ x, ENNReal.ofReal (θ x * f (v x)) ∂μ) ≤ c} := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨v, hv_mem, hv_tendsto⟩ := mem_closure_iff_seq_limit.mp hw
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_tendsto).exists_seq_tendsto_ae
  have h_ae_eq : ∀ᵐ x ∂μ,
      ENNReal.ofReal (θ x * f (w x)) =
        liminf (fun k => ENNReal.ofReal (θ x * f (v (ns k) x))) atTop := by
    filter_upwards [hns_ae] with x hx
    have h_cont_x : Continuous (fun z : E => ENNReal.ofReal (θ x * f z)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul hf_cont)
    exact (h_cont_x.tendsto (w x) |>.comp hx).liminf_eq.symm
  simp only [mem_ofPred_eq] at hv_mem ⊢
  calc
    (∫⁻ x, ENNReal.ofReal (θ x * f (w x)) ∂μ) =
        ∫⁻ x, liminf (fun k => ENNReal.ofReal (θ x * f (v (ns k) x))) atTop ∂μ :=
      lintegral_congr_ae h_ae_eq
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (θ x * f (v (ns k) x)) ∂μ) atTop :=
      lintegral_liminf_le' fun k => aemeasurable_ofReal_mul_comp hf_cont hθ (v (ns k))
    _ ≤ c :=
      liminf_le_of_frequently_le'
        (Eventually.frequently (Eventually.of_forall fun k => hv_mem (ns k)))

/-- **Weak lower semicontinuity of weighted convex integrals.** For a nonnegative convex integrand
and a nonnegative weight, `∫ θ f(u)` is lower semicontinuous under weak convergence in `Lᵖ`. -/
theorem lintegral_le_liminf_of_weakly_tendsto {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ v, 0 ≤ f v)
    {θ : α → ℝ} (hθ : AEStronglyMeasurable θ μ) (hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → Lp E p μ} {u₀ : Lp E p μ}
    (hweak : ∀ g : StrongDual ℝ (Lp E p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀))) :
    ∫⁻ x, ENNReal.ofReal (θ x * f (u₀ x)) ∂μ ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (θ x * f (u n x)) ∂μ) atTop := by
  have hf_cont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  exact AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convex_isClosed_sublevel
    (Φ := fun v : Lp E p μ => ∫⁻ x, ENNReal.ofReal (θ x * f (v x)) ∂μ)
    (fun c => convex_sublevel_lintegral hf hf_cont hf0 hθ hθ0 c)
    (fun c => isClosed_sublevel_lintegral hf_cont hθ c) hweak

end AnalysisBase.Convex
