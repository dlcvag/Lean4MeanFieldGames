/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Domains.TorusMeasureDetermination
import AnalysisBase.BoundedVariation.IntervalRepresentative
import AnalysisBase.BoundedVariation.CylinderMeasureLimit
import AnalysisBase.BoundedVariation.WithDensityIntegral

/-!
# Spatial moments of a time measure on the periodic cylinder

For a finite signed measure `τ` on `ℝ × β` and a bounded measurable `g : β → ℝ`, the *time marginal*
`timeMarginal τ g` is the signed measure `(g ∘ snd) τ` pushed forward to the time line. When `τ`
is the weak time derivative of `u ∈ L¹((0,T) × 𝕋ᵈ)`, the spatial moment `t ↦ ∫ u(t,x) g(x) dx`
has `timeMarginal τ g` as its weak derivative, for smooth periodic `g`.

* `AnalysisBase.BoundedVariation.integral_withDensity_lsmul`: the integral against a signed measure
  with a bounded density.
* `AnalysisBase.BoundedVariation.timeMarginal`, `timeMarginal_apply`,
  `timeMarginal_variation_null`, `integral_timeMarginal`.
* `AnalysisBase.BoundedVariation.interval_primitive`: a one-dimensional primitive formula with
  an unknown additive constant, extracted from `interval_derivative_iff_normalized`.
* `AnalysisBase.BoundedVariation.slice_primitive`: the spatial moments of `u` are a cumulative
  distribution of the time marginal, plus a constant, almost everywhere in time.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- The integral of a bounded measurable function against a signed measure with a bounded
measurable density. -/
theorem integral_withDensity_lsmul {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α)
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {g : α → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ x, ‖g x‖ ≤ D) :
    (∫ᵛ x, g x ∂•(μ.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ))) = ∫ᵛ x, g x * f x ∂•μ := by
  classical
  have hfI : μ.Integrable f :=
    integrable_of_bounded_signed μ hf.aestronglyMeasurable (Eventually.of_forall hC)
  set ν := μ.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ) with hνdef
  have hν : ∀ s, ν s = ∫ᵛ x in s, f x ∂•μ := fun s => VectorMeasure.withDensity_apply hfI
  have hfi (s : SimpleFunc α ℝ) : μ.Integrable (fun x => s x * f x) := by
    obtain ⟨D', hD'⟩ := s.exists_forall_norm_le
    exact hfI.bdd_mul s.aestronglyMeasurable (Eventually.of_forall hD')
  have hsimple (s : SimpleFunc α ℝ) :
      (∫ᵛ x, s x ∂•ν) = ∫ᵛ x, s x * f x ∂•μ := by
    induction s using SimpleFunc.induction with
    | @const c s hs =>
      simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
      change (∫ᵛ x, s.indicator (fun _ => c) x ∂•ν) =
        ∫ᵛ x, s.indicator (fun _ => c) x * f x ∂•μ
      rw [VectorMeasure.integral_indicator_const _ hs, hν _]
      have hi : (fun x => s.indicator (fun _ => c) x * f x) =
          s.indicator (fun x => c * f x) := by
        funext x; by_cases hx : x ∈ s <;> simp [hx]
      rw [hi, VectorMeasure.integral_indicator hs]
      simpa [smul_eq_mul] using
        (VectorMeasure.integral_fun_smul (μ.restrict s)
          (ContinuousLinearMap.lsmul ℝ ℝ) c f).symm
    | @add s t hd hs ht =>
      simp only [SimpleFunc.coe_add, Pi.add_apply, add_mul]
      rw [VectorMeasure.integral_fun_add s.integrable_of_isFiniteMeasure
        t.integrable_of_isFiniteMeasure, VectorMeasure.integral_fun_add (hfi s) (hfi t), hs, ht]
  let S := SimpleFunc.approxOn g hg univ 0 (mem_univ 0)
  have hS (n x) : ‖S n x‖ ≤ 2 * D := by
    have hb := SimpleFunc.norm_approxOn_zero_le hg (mem_univ (0 : ℝ)) x n
    exact hb.trans (by linarith [hD x])
  have hlim (x) : Tendsto (fun n => S n x) atTop (𝓝 (g x)) :=
    SimpleFunc.tendsto_approxOn hg (mem_univ 0) (by simp)
  have hl := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ) (fun _ => 2 * D)
    (fun n => (S n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hS n)) (Eventually.of_forall hlim)
  have hr := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (fun x => (2 * D) * ‖f x‖)
    (fun n => (S n).aestronglyMeasurable.mul hfI.aestronglyMeasurable)
    (hfI.norm.const_mul _) (fun n => Eventually.of_forall fun x => by
      change ‖S n x * f x‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hS n x) (norm_nonneg _))
    (Eventually.of_forall fun x => (hlim x).mul_const (f x))
  simp_rw [hsimple] at hl
  exact tendsto_nhds_unique hl hr

section Marginal

variable {β : Type*} [MeasurableSpace β]

/-- The time marginal of `g(x) dτ(t,x)`: the signed measure `A ↦ ∫ᵛ_{A × β} g(x) dτ(t,x)`. -/
def timeMarginal (τ : SignedMeasure (ℝ × β)) (g : β → ℝ) : SignedMeasure ℝ :=
  (τ.withDensity (fun z => g z.2) (ContinuousLinearMap.lsmul ℝ ℝ)).map Prod.fst

theorem integrable_comp_snd {τ : SignedMeasure (ℝ × β)} {g : β → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : τ.Integrable (fun z => g z.2) :=
  integrable_of_bounded_signed τ (hg.comp measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => hC z.2)

theorem timeMarginal_apply {τ : SignedMeasure (ℝ × β)} {g : β → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) {A : Set ℝ} (hA : MeasurableSet A) :
    timeMarginal τ g A = ∫ᵛ z in Prod.fst ⁻¹' A, g z.2 ∂•τ := by
  rw [timeMarginal, VectorMeasure.map_apply _ measurable_fst hA,
    VectorMeasure.withDensity_apply (integrable_comp_snd hg hC)]

/-- If `τ` lives on `(0,T) × β`, its time marginals live on `(0,T)`. -/
theorem timeMarginal_variation_null {τ : SignedMeasure (ℝ × β)} {g : β → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) {T : ℝ}
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set β))ᶜ = 0) :
    (timeMarginal τ g).variation (Ioo 0 T)ᶜ = 0 := by
  rw [VectorMeasure.variation_apply_eq_zero measurableSet_Ioo.compl]
  intro s hs hsm
  rw [timeMarginal_apply hg hC hsm]
  apply VectorMeasure.setIntegral_of_variation_apply_eq_zero
  apply measure_mono_null _ hτ
  intro z hz hzc
  exact hs hz hzc.1

/-- The integral of a bounded continuous function of time against a time marginal. -/
theorem integral_timeMarginal {τ : SignedMeasure (ℝ × β)} {g : β → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {D : ℝ}
    (hD : ∀ t, ‖ψ t‖ ≤ D) :
    (timeMarginal τ g).Integrable ψ ∧
      (∫ᵛ t, ψ t ∂•(timeMarginal τ g)) = ∫ᵛ z, ψ z.1 * g z.2 ∂•τ := by
  have hW := integrable_comp_snd (τ := τ) hg hC
  have hWi : (τ.withDensity (fun z => g z.2) (ContinuousLinearMap.lsmul ℝ ℝ)).Integrable
      (ψ ∘ Prod.fst) :=
    integrable_of_bounded_signed _ (hψ.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hD z.1)
  have hm := hψ.aestronglyMeasurable
    (μ := (τ.withDensity (fun z => g z.2) (ContinuousLinearMap.lsmul ℝ ℝ)).variation.map
      Prod.fst)
  refine ⟨VectorMeasure.Integrable.map hm hWi, ?_⟩
  rw [timeMarginal, VectorMeasure.integral_map measurable_fst hm hWi]
  exact integral_withDensity_lsmul τ (hg.comp measurable_snd) (fun z => hC z.2)
    (hψ.measurable.comp measurable_fst) (fun z => hD z.1)

/-- A finite signed measure on `(0,T)` that is the distributional derivative of an `L¹` function
`f` has `f = ν((-∞,t]) + c` almost everywhere, for some constant `c`. This is the one-dimensional
theorem `interval_derivative_iff_normalized` with the normalized representative removed. -/
theorem interval_primitive {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (ν : SignedMeasure ℝ)
    (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hν : ν.variation (Ioo 0 T)ᶜ = 0)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      ν.Integrable ψ ∧
        Integrable (fun t => f t * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
        (∫ᵛ t, ψ t ∂•ν) = -(∫ t in Ioo 0 T, f t * deriv ψ t)) :
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), f t = ν (Iic t) + c := by
  obtain ⟨v, hvf, hv, hvr, hvT, hvl, hvR, hνv, -, -⟩ :=
    (interval_derivative_iff_normalized hT f ν).mp ⟨hf, hν, hweak⟩
  have hbot : Tendsto v atBot (𝓝 (v 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (hvl t ht).symm
  have heq (t : ℝ) : ν (Iic t) + v 0 = v t := by
    rw [hνv, hv.vectorMeasure_Iic, (hvr t).rightLim_eq, hbot.limUnder_eq]
    ring
  refine ⟨v 0, ?_⟩
  filter_upwards [hvf] with t ht
  rw [← ht]
  exact (heq t).symm

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

theorem exists_bound_toTorus (θ : SmoothPeriodic d) : ∃ C : ℝ, ∀ x, ‖θ.toTorus x‖ ≤ C :=
  (HasCompactSupport.of_compactSpace θ.toTorus).exists_bound_of_continuous
    (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ)

theorem measurable_toTorus (θ : SmoothPeriodic d) : Measurable θ.toTorus :=
  (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ).measurable

/-- The weak time-derivative identity of the cylinder, as a hypothesis. -/
def TimeIdentity (d : ℕ) (T : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) : Prop :=
  ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
    τ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•τ) = -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)

theorem integrable_mul_toTorus (hu : Integrable u (cylinderMeasure d T)) (θ : SmoothPeriodic d) :
    Integrable (fun z => u z * θ.toTorus z.2) (cylinderMeasure d T) := by
  obtain ⟨C, hC⟩ := exists_bound_toTorus θ
  exact hu.mul_bdd ((measurable_toTorus θ).comp measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => hC z.2)

/-- **Spatial moments are cumulative distributions.** For a smooth periodic `θ`, the moment
`t ↦ ∫ u(t,x) θ(x) dx` equals `timeMarginal τ θ (-∞,t]` plus a constant, almost everywhere. -/
theorem slice_primitive (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) (θ : SmoothPeriodic d) :
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∫ x, u (t, x) * θ.toTorus x ∂torusMeasure d = timeMarginal τ θ.toTorus (Iic t) + c := by
  obtain ⟨C, hC⟩ := exists_bound_toTorus θ
  have hg := measurable_toTorus θ
  have hI := integrable_mul_toTorus hu θ
  have hI' : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => u z * θ.toTorus z.2)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hI
  refine interval_primitive hT _ _ hI'.integral_prod_left
    (timeMarginal_variation_null hg hC hτ) ?_
  intro ψ hψ hc hi
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hψ.continuous
  obtain ⟨E, hE⟩ := hc.deriv.exists_bound_of_continuous hψ.continuous_deriv_one
  have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hi h).1.false)
  have hT0 : ψ T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hi h).2.false)
  have hm := integral_timeMarginal (τ := τ) hg hC hψ.continuous hD
  have hw := (htime (C1PeriodicTest.separated ψ hψ θ)
    (C1PeriodicTest.separated_interiorTime hψ θ h0 hT0)).2.2
  simp only [C1PeriodicTest.separated_toCylinder, C1PeriodicTest.separated_timeDeriv] at hw
  have hJ : Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      u z * (deriv ψ z.1 * θ.toTorus z.2)) (cylinderMeasure d T) := by
    refine (hu.mul_bdd (((hψ.continuous_deriv_one.measurable.comp measurable_fst).mul
      ((measurable_toTorus θ).comp measurable_snd)).aestronglyMeasurable) (c := E * C)
      (Eventually.of_forall fun z => ?_))
    rw [norm_mul]
    exact mul_le_mul (hE z.1) (hC z.2) (norm_nonneg _) ((norm_nonneg _).trans (hE z.1))
  have hJ' : Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      u z * (deriv ψ z.1 * θ.toTorus z.2))
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hJ
  have hpt (t : ℝ) : ∫ x, u (t, x) * (deriv ψ t * θ.toTorus x) ∂torusMeasure d =
      (∫ x, u (t, x) * θ.toTorus x ∂torusMeasure d) * deriv ψ t := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  refine ⟨hm.1, ?_, ?_⟩
  · refine hJ'.integral_prod_left.congr (Eventually.of_forall fun t => ?_)
    exact hpt t
  · rw [hm.2]
    have hfub := cylinder_fubini (T := T) hJ
    simp only [hpt] at hfub
    rw [hw, hfub]

end Marginal

end

end AnalysisBase.BoundedVariation
