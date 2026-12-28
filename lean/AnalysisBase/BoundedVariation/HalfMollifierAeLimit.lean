/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierAe
import AnalysisBase.BoundedVariation.HalfKernelLebesgueCylinder

/-!
# Almost everywhere convergence of half mollifications of an `L¹` function

`main.tex` 2487-2492 ("by the same adapted Lebesgue differentiation argument applied to this
`L¹`-function"): for `u ∈ L¹((0,T) × 𝕋ᵈ)`, extended by `0` for `t ≥ T` (and `t ≤ 0`),
`halfMollify K_n u* (z) → u(z)` for a.e. `z ∈ (0,T) × 𝕋ᵈ`.
This is the argument used for `h⁻` in `limsup_integral_mul_halfMollify`, stated on its own.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Domains.PeriodicYoung
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- **A.e. convergence of the half mollification of an `L¹` function, extended by `0`.** -/
theorem tendsto_halfMollify_extend_ae {T : ℝ} (hT : 0 < T) {ξ τ : ℕ → ℝ} (hξ : Antitone ξ)
    (hτ : Antitone τ) (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n) (hξl : Tendsto ξ atTop (𝓝 0))
    (hτl : Tendsto τ atTop (𝓝 0)) {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {Mt Mx : ℝ}
    (hζtd : ContDiff ℝ ∞ ζt) (hζxd : ContDiff ℝ ∞ ζx)
    (hζt : Function.support ζt ⊆ Ioo 0 1) (hζx : Function.support ζx ⊆ Metric.closedBall 0 1)
    (hζt0 : ∀ s, 0 ≤ ζt s) (hζx0 : ∀ y, 0 ≤ ζx y) (hMt : ∀ s, ζt s ≤ Mt) (hMx : ∀ y, ζx y ≤ Mx)
    (hζt1 : ∫ s, ζt s = 1) (hζx1 : ∫ y, ζx y = 1)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ} (hu : Integrable u (cylinderMeasure d T)) :
    ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => halfMollify (halfKernel ζt ζx (τ n) (ξ n))
      (extendTerminal T u (fun _ => 0)) (cylinderSection d z)) atTop (𝓝 (u z)) := by
  set μ := cylinderMeasure d T with hμ
  set ν : Measure (ℝ × UnitAddTorus (Fin d)) :=
    (volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d) with hν
  set K : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n => halfKernel ζt ζx (τ n) (ξ n) with hK
  have hKs : ∀ n v, K n v ≠ 0 → ‖v‖ ≤ τ n + ξ n := fun n v hv =>
    norm_le_of_halfKernel_ne_zero hζt hζx (hτ0 n) (hξ0 n) hv
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hsub : Ioo 0 T ⊆ Ioo (-2) (T + 2) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hacμ : μ ≪ ν :=
    Measure.AbsolutelyContinuous.prod (Measure.restrict_mono hsub le_rfl).absolutelyContinuous
      (Measure.AbsolutelyContinuous.refl _)
  have hzero : MemLp (fun _ : UnitAddTorus (Fin d) => (0 : ℝ)) ⊤ (torusMeasure d) := memLp_const 0
  have hfN : MemLp (extendTerminal T u (fun _ => 0)) 1 ν :=
    memLp_extendTerminal hT (memLp_one_iff_integrable.2 hu) hzero
  set θ := hfN.aestronglyMeasurable.mk (extendTerminal T u (fun _ => 0)) with hθ
  have hθm : Measurable θ := hfN.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hθae : extendTerminal T u (fun _ => 0) =ᵐ[ν] θ := hfN.aestronglyMeasurable.ae_eq_mk
  have hθL : MemLp θ (ENNReal.ofReal 1) ν := by
    simpa using hfN.ae_eq hθae
  have hleb := tendsto_halfMollify_halfKernel_cylinder hξ hτ hξ0 hτ0 hξl hτl (σ := 1) le_rfl
    hθm hθL (G := id) continuous_id (A := 1) zero_le_one
    (fun s => by simp only [id, Real.rpow_one, Real.norm_eq_abs, one_mul]; linarith [abs_nonneg s])
    hζt hζx hζt0 hζx0 hMt hMx hζtd.continuous hζxd.continuous hζt1 hζx1
  filter_upwards [hleb, ht, hacμ.ae_eq hθae] with z hz hzt hzeq
  have hθz : θ z = u z := by
    rw [← hzeq]; simp only [extendTerminal_of_mem hzt.1 hzt.2]
  have hev : ∀ᶠ n in atTop, τ n + ξ n < 1 := by
    have := hτl.add hξl
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  rw [← hθz]
  refine (hz.congr' ?_)
  filter_upwards [hev] with n hn
  symm
  refine halfMollify_congr_ae (I := Ioo (-2) (T + 2)) measurableSet_Ioo hθae (K n)
    (cylinderSection d z) (fun v hv => ?_)
  have h1 : ‖v‖ < 1 := lt_of_le_of_lt (hKs n v hv) hn
  have h2 : ‖v.1‖ < 1 := lt_of_le_of_lt (norm_fst_le _) h1
  rw [Real.norm_eq_abs, abs_lt] at h2
  simp only [cylinderSection]
  exact ⟨by linarith [hzt.1, h2.1], by linarith [hzt.2, h2.2]⟩

end

end AnalysisBase.BoundedVariation
