/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderTrace
import AnalysisBase.Sobolev.CylinderGreen

/-!
# Canonical integral representatives for cylinder weak time derivatives

Every pair `(f, g)` satisfying `HasWeakTimeDeriv f g` on `(0, T) × 𝕋^d` with `0 < T` admits an
explicit canonical representative `canonicalRep T f g` that is absolutely continuous in time on
almost every spatial fibre, agrees with `f` almost everywhere on the cylinder, and has classical
time derivative `g` almost everywhere along almost every spatial fibre.

When `f` and `g` belong to `L^p((0, T) × 𝕋^d)` (`1 ≤ p ≤ ∞`), the slices of `canonicalRep T f g`
define a continuous curve `[0, T] → L^p(𝕋^d)` (`IsTimeRepresentative`), providing the foundation
for the bounded slice trace operator on `SobolevGraph d T p`.

`scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun` and `canonicalRep` are defined in
`AnalysisBase.Spec.Sobolev.CylinderTrace`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace

namespace AnalysisBase.Sobolev.CylinderRepresentative

noncomputable section

@[simp]
theorem scalarTerminalPrimitive_terminal {d : ℕ} (T : ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    scalarTerminalPrimitive T g (T, x) = 0 := by
  simp [scalarTerminalPrimitive]

theorem scalarTerminalPrimitive_eq_integral_symm {d : ℕ} (T : ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    scalarTerminalPrimitive T g (t, x) = ∫ s in T..t, g (s, x) := by
  unfold scalarTerminalPrimitive
  rw [intervalIntegral.integral_symm T t, neg_neg]

@[simp]
theorem canonicalRep_terminal {d : ℕ} (T : ℝ) (f g : ℝ × UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    canonicalRep T f g (T, x) = terminalTraceFun T f g x := by
  simp [canonicalRep]

/-- Fibrewise interval integrability on subintervals of `[0, T]` for an integrable cylinder
function. -/
theorem ae_intervalIntegrable_of_integrable {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T)) :
    ∀ᵐ x ∂torusMeasure d,
      Integrable (fun s => g (s, x)) (volume.restrict (Ioo 0 T)) ∧
      IntervalIntegrable (fun s => g (s, x)) volume 0 T := by
  filter_upwards [hg.prod_left_ae] with x hgx
  refine ⟨hgx, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  exact hgx

/-- Pointwise bound on the scalar terminal primitive for `t ∈ Icc 0 T`. -/
theorem norm_scalarTerminalPrimitive_le {d : ℕ} {T : ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : UnitAddTorus (Fin d)}
    (hgx : Integrable (fun s => g (s, x)) (volume.restrict (Ioo 0 T))) :
    ‖scalarTerminalPrimitive T g (t, x)‖ ≤ ∫ s in Ioo 0 T, ‖g (s, x)‖ := by
  rw [scalarTerminalPrimitive, norm_neg, intervalIntegral.integral_of_le ht.2]
  calc
    ‖∫ s in Ioc t T, g (s, x)‖ ≤ ∫ s in Ioc t T, ‖g (s, x)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc 0 T, ‖g (s, x)‖ := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => norm_nonneg _) ?_
      · rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact hgx.norm
      · exact Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
    _ = ∫ s in Ioo 0 T, ‖g (s, x)‖ := integral_Ioc_eq_integral_Ioo

/-- The scalar terminal primitive of an integrable cylinder function is integrable on the
cylinder. -/
theorem integrable_scalarTerminalPrimitive {d : ℕ} {T : ℝ} (_hT : 0 ≤ T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T)) :
    Integrable (scalarTerminalPrimitive T g) (cylinderMeasure d T) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  have hqmp : QuasiMeasurePreserving
      (fun p : ℝ × (ℝ × UnitAddTorus (Fin d)) => (p.1, p.2.2))
      (μT.prod (cylinderMeasure d T)) (cylinderMeasure d T) := by
    unfold cylinderMeasure
    exact (MeasurePreserving.id μT).quasiMeasurePreserving.prodMap
      Measure.quasiMeasurePreserving_snd
  have hg_meas : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × UnitAddTorus (Fin d)) => -g (p.1, p.2.2))
      (μT.prod (cylinderMeasure d T)) :=
    hg.neg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have h_meas_set : MeasurableSet {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | p.2.1 < p.1} :=
    measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
  have hK_meas : AEStronglyMeasurable
      (Set.indicator {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | p.2.1 < p.1}
        (fun p => -g (p.1, p.2.2)))
      (μT.prod (cylinderMeasure d T)) :=
    hg_meas.indicator h_meas_set
  have h_int_meas : AEStronglyMeasurable
      (fun z : ℝ × UnitAddTorus (Fin d) =>
        ∫ s, Set.indicator {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | p.2.1 < p.1}
          (fun p => -g (p.1, p.2.2)) (s, z) ∂μT)
      (cylinderMeasure d T) :=
    hK_meas.prod_swap.integral_prod_right'
  have ht_ae : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hP_meas : AEStronglyMeasurable (scalarTerminalPrimitive T g) (cylinderMeasure d T) := by
    refine h_int_meas.congr ?_
    filter_upwards [ht_ae] with z hz
    dsimp only [scalarTerminalPrimitive, μT]
    have h_ind_eq : (fun s : ℝ =>
        {p : ℝ × (ℝ × UnitAddTorus (Fin d)) | p.2.1 < p.1}.indicator
          (fun p => -g (p.1, p.2.2)) (s, z)) =
        (Ioi z.1).indicator (fun s => -g (s, z.2)) := by
      ext s
      by_cases hsz : z.1 < s <;> simp [hsz]
    rw [h_ind_eq, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have h_set : Ioi z.1 ∩ Ioo 0 T = Ioo z.1 T := by
      ext s
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨hz.1.trans h.1, h.2⟩⟩⟩
    rw [h_set, integral_neg, intervalIntegral.integral_of_le hz.2.le,
      integral_Ioc_eq_integral_Ioo]
  have h_bound_torus : Integrable (fun x => ∫ s in Ioo 0 T, ‖g (s, x)‖) (torusMeasure d) :=
    hg.norm.integral_prod_right
  have h_bound_cyl : Integrable
      (fun z : ℝ × UnitAddTorus (Fin d) => ∫ s in Ioo 0 T, ‖g (s, z.2)‖)
      (cylinderMeasure d T) :=
    h_bound_torus.comp_snd (volume.restrict (Ioo 0 T))
  refine Integrable.mono' h_bound_cyl hP_meas ?_
  have hx_ae : ∀ᵐ z ∂cylinderMeasure d T,
      Integrable (fun s => g (s, z.2)) (volume.restrict (Ioo 0 T)) :=
    Measure.quasiMeasurePreserving_snd.ae hg.prod_left_ae
  filter_upwards [ht_ae, hx_ae] with z hz hgx
  exact norm_scalarTerminalPrimitive_le (Ioo_subset_Icc_self hz) hgx

/-- Integration by parts for the scalar terminal primitive against an arbitrary `C¹` periodic test
retains only the initial face at `t = 0`. -/
theorem integral_scalarTerminalPrimitive_timeDeriv {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T))
    (φ : C1PeriodicTest d) :
    (∫ z, scalarTerminalPrimitive T g z * φ.timeDeriv z ∂cylinderMeasure d T) =
      -(∫ x, scalarTerminalPrimitive T g (0, x) * φ.toCylinder (0, x) ∂torusMeasure d) -
      ∫ z, g z * φ.toCylinder z ∂cylinderMeasure d T := by
  have hP_int := integrable_scalarTerminalPrimitive hT hg
  have hPφ := integrable_mul_test hP_int (φ.timeDeriv_memLp_top T)
  have hgφ := integrable_mul_test hg (φ.toCylinder_memLp_top T)
  have hP0_int : Integrable (fun x => scalarTerminalPrimitive T g (0, x)) (torusMeasure d) := by
    have h0 : (fun x => scalarTerminalPrimitive T g (0, x)) =
        fun x => -(∫ s in Ioo 0 T, g (s, x)) := by
      ext x
      rw [scalarTerminalPrimitive, intervalIntegral.integral_of_le hT,
        integral_Ioc_eq_integral_Ioo]
    rw [h0]
    exact hg.integral_prod_right.neg
  have hP0φ0 : Integrable
      (fun x => scalarTerminalPrimitive T g (0, x) * φ.toCylinder (0, x)) (torusMeasure d) :=
    hP0_int.mul_of_top_left (φ.slice_memLp_top 0)
  simp only [cylinderMeasure] at hPφ hgφ ⊢
  rw [integral_prod_symm _ hPφ, integral_prod_symm _ hgφ]
  have heq : (fun x => ∫ t in Ioo 0 T, scalarTerminalPrimitive T g (t, x) * φ.timeDeriv (t, x))
      =ᵐ[torusMeasure d]
      fun x => -(scalarTerminalPrimitive T g (0, x) * φ.toCylinder (0, x)) -
        ∫ t in Ioo 0 T, g (t, x) * φ.toCylinder (t, x) := by
    filter_upwards [ae_intervalIntegrable_of_integrable hT hg] with x ⟨_, hgx_iv⟩
    have hP_ac : AbsolutelyContinuousOnInterval
        (fun t => scalarTerminalPrimitive T g (t, x)) 0 T := by
      have hsymm := (hgx_iv.symm).absolutelyContinuousOnInterval_intervalIntegral
        (a := T) left_mem_uIcc
      exact hsymm.symm.congr fun t _ => (scalarTerminalPrimitive_eq_integral_symm T g t x).symm
    have hφ_ac : AbsolutelyContinuousOnInterval (fun t => φ.toCylinder (t, x)) 0 T :=
      (φ.contDiff_time x).contDiffOn.absolutelyContinuousOnInterval
    have h_ibp := hP_ac.integral_mul_deriv_eq_deriv_mul hφ_ac
    have hφ_deriv : ∀ t, deriv (fun s => φ.toCylinder (s, x)) t = φ.timeDeriv (t, x) :=
      fun t => (φ.hasDerivAt_time x t).deriv
    have hP_deriv : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        deriv (fun s => scalarTerminalPrimitive T g (s, x)) t = g (t, x) := by
      filter_upwards [ae_restrict_of_ae hgx_iv.ae_hasDerivAt_integral,
        ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      have ht_uIcc : t ∈ uIcc 0 T := by
        rw [uIcc_of_le hT]
        exact Ioo_subset_Icc_self ht_mem
      have h_eq_fn : (fun s => scalarTerminalPrimitive T g (s, x)) =
          fun s => ∫ r in T..s, g (r, x) := by
        funext s
        exact scalarTerminalPrimitive_eq_integral_symm T g s x
      rw [h_eq_fn]
      exact (ht ht_uIcc T right_mem_uIcc).deriv
    have h_lhs : (∫ t in (0 : ℝ)..T,
        scalarTerminalPrimitive T g (t, x) * deriv (fun s => φ.toCylinder (s, x)) t) =
        ∫ t in Ioo 0 T, scalarTerminalPrimitive T g (t, x) * φ.timeDeriv (t, x) := by
      simp_rw [hφ_deriv, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
    have h_rhs : (∫ t in (0 : ℝ)..T,
        deriv (fun s => scalarTerminalPrimitive T g (s, x)) t * φ.toCylinder (t, x)) =
        ∫ t in Ioo 0 T, g (t, x) * φ.toCylinder (t, x) := by
      rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hP_deriv] with t ht
      rw [ht]
    rw [← h_lhs, h_ibp, h_rhs, scalarTerminalPrimitive_terminal, zero_mul, zero_sub]
  have hP0φ0_neg : Integrable
      (fun x => -(scalarTerminalPrimitive T g (0, x) * φ.toCylinder (0, x))) (torusMeasure d) :=
    hP0φ0.neg
  have hgφ_right : Integrable
      (fun x => ∫ t in Ioo 0 T, g (t, x) * φ.toCylinder (t, x)) (torusMeasure d) :=
    hgφ.integral_prod_right
  rw [integral_congr_ae heq, integral_sub hP0φ0_neg hgφ_right, integral_neg]

/-- The scalar terminal primitive has weak time derivative `g`. -/
theorem hasWeakTimeDeriv_scalarTerminalPrimitive {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T)) :
    HasWeakTimeDeriv (d := d) (T := T) (scalarTerminalPrimitive T g) g := by
  refine ⟨integrable_scalarTerminalPrimitive hT hg, hg, fun φ hφ => ?_⟩
  have h := integral_scalarTerminalPrimitive_timeDeriv hT hg φ
  have h0 : ∀ x, φ.toCylinder (0, x) = 0 := fun x => hφ.1 _
  simp only [h0, mul_zero, integral_zero, neg_zero, zero_sub] at h
  linarith

/-- If a cylinder function `w` has zero weak time derivative on `(0, T) × 𝕋^d` with `0 < T`, then
`w` agrees almost everywhere with its spatial time mean `z ↦ timeMean T w z.2`. -/
theorem HasWeakTimeDeriv.ae_eq_timeMean_of_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {w : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw : HasWeakTimeDeriv (d := d) (T := T) w 0) :
    w =ᵐ[cylinderMeasure d T] fun z => timeMean T w z.2 := by
  have hw_mean_torus : Integrable (timeMean T w) (torusMeasure d) :=
    hw.1.integral_prod_right.const_mul T⁻¹
  have hw_mean_cyl : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => timeMean T w z.2)
      (cylinderMeasure d T) :=
    hw_mean_torus.comp_snd (volume.restrict (Ioo 0 T))
  rw [← sub_ae_eq_zero]
  refine ae_eq_zero_of_integral_separated_contDiff_smoothPeriodic (hw.1.sub hw_mean_cyl)
    fun η hη_smooth hη_supp hη_tsupp ψ => ?_
  let c : ℝ := T⁻¹ * ∫ s in (0 : ℝ)..T, η s
  let H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (η s - c)
  have hηc_cont : Continuous (fun s => η s - c) := hη_smooth.continuous.sub continuous_const
  have hH_deriv : ∀ t, HasDerivAt H (η t - c) t := fun t =>
    intervalIntegral.integral_hasStrictDerivAt_right
      (hηc_cont.intervalIntegrable 0 t)
      (hηc_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hηc_cont.continuousAt |>.hasDerivAt
  have hH_deriv_eq : deriv H = fun t => η t - c := by
    ext t
    exact (hH_deriv t).deriv
  have hH_c1 : ContDiff ℝ 1 H :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hH_deriv t).differentiableAt,
      hH_deriv_eq.symm ▸ hηc_cont⟩
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have hHT : H T = 0 := by
    dsimp [H, c]
    rw [intervalIntegral.integral_sub (hη_smooth.continuous.intervalIntegrable 0 T)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, sub_self]
  let φ := C1PeriodicTest.separated H hH_c1 ψ
  have hφ_int : φ.InteriorTime T := C1PeriodicTest.separated_interiorTime hH_c1 ψ hH0 hHT
  have hw_ibp := hw.2.2 φ hφ_int
  simp only [Pi.zero_apply, zero_mul, integral_zero] at hw_ibp
  have hw_ibp' : ∫ z, w z * ((η z.1 - c) * ψ.toTorus z.2) ∂cylinderMeasure d T = 0 := by
    have h0 : ∫ z, w z * φ.timeDeriv z ∂cylinderMeasure d T = 0 := by linarith
    simpa [φ, hH_deriv_eq] using h0
  have hη_top : MemLp (fun z : ℝ × UnitAddTorus (Fin d) => η z.1 * ψ.toTorus z.2) ⊤
      (cylinderMeasure d T) :=
    continuous_comp_cylinderSection_memLp_top
      ((hη_smooth.continuous.comp continuous_fst).mul (ψ.smooth.continuous.comp continuous_snd))
  have hc_top : MemLp (fun z : ℝ × UnitAddTorus (Fin d) => c * ψ.toTorus z.2) ⊤
      (cylinderMeasure d T) :=
    continuous_comp_cylinderSection_memLp_top
      (continuous_const.mul (ψ.smooth.continuous.comp continuous_snd))
  have hwη_int := integrable_mul_test hw.1 hη_top
  have hwc_int := integrable_mul_test hw.1 hc_top
  have hmη_int := integrable_mul_test hw_mean_cyl hη_top
  have hw_eq_c : ∫ z, w z * (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T =
      ∫ z, w z * (c * ψ.toTorus z.2) ∂cylinderMeasure d T := by
    rw [← sub_eq_zero, ← integral_sub hwη_int hwc_int]
    convert hw_ibp' using 2
    ext z
    ring
  have hm_eq_c : ∫ z, timeMean T w z.2 * (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T =
      ∫ z, w z * (c * ψ.toTorus z.2) ∂cylinderMeasure d T := by
    simp only [cylinderMeasure] at hmη_int hwc_int ⊢
    rw [integral_prod_symm _ hmη_int, integral_prod_symm _ hwc_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [timeMean, c]
    have h_int_η : ∫ t in Ioo 0 T, η t = ∫ s in (0 : ℝ)..T, η s := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    calc
      ∫ t in Ioo 0 T, T⁻¹ * (∫ s in Ioo 0 T, w (s, x)) * (η t * ψ.toTorus x)
          = ∫ t in Ioo 0 T, (T⁻¹ * (∫ s in Ioo 0 T, w (s, x)) * ψ.toTorus x) * η t := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            ring
      _ = (T⁻¹ * (∫ s in Ioo 0 T, w (s, x)) * ψ.toTorus x) * ∫ t in Ioo 0 T, η t :=
            integral_const_mul _ _
      _ = (∫ s in Ioo 0 T, w (s, x)) * (T⁻¹ * (∫ s in (0 : ℝ)..T, η s) * ψ.toTorus x) := by
            rw [h_int_η]
            ring
      _ = ∫ t in Ioo 0 T, w (t, x) * (T⁻¹ * (∫ s in (0 : ℝ)..T, η s) * ψ.toTorus x) := by
            rw [← integral_mul_const]
  calc
    ∫ z, (fun z : ℝ × UnitAddTorus (Fin d) => w z - timeMean T w z.2) z *
        (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T
        = (∫ z, w z * (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T) -
          ∫ z, timeMean T w z.2 * (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T := by
          rw [← integral_sub hwη_int hmη_int]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          ring
    _ = 0 := by rw [hw_eq_c, hm_eq_c, sub_self]

/-- Every pair `(f, g)` satisfying `HasWeakTimeDeriv f g` on `(0, T) × 𝕋^d` (`0 < T`) agrees
almost everywhere with its canonical integral representative `canonicalRep T f g`. -/
theorem HasWeakTimeDeriv.ae_eq_canonicalRep {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakTimeDeriv (d := d) (T := T) f g) :
    f =ᵐ[cylinderMeasure d T] canonicalRep T f g := by
  have hP := hasWeakTimeDeriv_scalarTerminalPrimitive hT.le hfg.2.1
  have hw : HasWeakTimeDeriv (d := d) (T := T)
      (fun z => f z - scalarTerminalPrimitive T g z) 0 := by
    refine ⟨hfg.1.sub hP.1, integrable_zero _ _ _, fun φ hφ => ?_⟩
    have hfφ := integrable_mul_test hfg.1 (φ.timeDeriv_memLp_top T)
    have hPφ := integrable_mul_test hP.1 (φ.timeDeriv_memLp_top T)
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    have hsub : (∫ z, (f z - scalarTerminalPrimitive T g z) * φ.timeDeriv z
        ∂cylinderMeasure d T) =
        (∫ z, f z * φ.timeDeriv z ∂cylinderMeasure d T) -
          ∫ z, scalarTerminalPrimitive T g z * φ.timeDeriv z ∂cylinderMeasure d T := by
      rw [← integral_sub hfφ hPφ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ring
    have h1 := hfg.2.2 φ hφ
    have h2 := hP.2.2 φ hφ
    linarith
  have hw_ae := HasWeakTimeDeriv.ae_eq_timeMean_of_zero hT hw
  filter_upwards [hw_ae] with z hz
  dsimp [canonicalRep, terminalTraceFun] at hz ⊢
  linarith

/-- The reconstructed terminal trace `terminalTraceFun T f g` is integrable on the torus whenever
`f` and `g` are integrable on the cylinder. -/
theorem integrable_terminalTraceFun {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T))
    (hg : Integrable g (cylinderMeasure d T)) :
    Integrable (terminalTraceFun T f g) (torusMeasure d) :=
  (hf.sub (integrable_scalarTerminalPrimitive hT hg)).integral_prod_right.const_mul T⁻¹

/-- Every slice `x ↦ canonicalRep T f g (s, x)` for `s ∈ Icc 0 T` is integrable on the torus. -/
theorem integrable_canonicalRep_slice {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T))
    (hg : Integrable g (cylinderMeasure d T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Integrable (fun x => canonicalRep T f g (s, x)) (torusMeasure d) := by
  refine (integrable_terminalTraceFun hT hf hg).add ?_
  have hPs : (fun x => scalarTerminalPrimitive T g (s, x)) =
      fun x => -∫ t in Ioc s T, g (t, x) ∂volume.restrict (Ioo 0 T) := by
    ext x
    rw [scalarTerminalPrimitive, intervalIntegral.integral_of_le hs.2,
      Measure.restrict_restrict measurableSet_Ioc]
    have h_inter : Ioc s T ∩ Ioo 0 T = Ioo s T := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
      exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, ⟨lt_of_le_of_lt hs.1 h.1, h.2⟩⟩⟩
    rw [h_inter, integral_Ioc_eq_integral_Ioo]
  rw [hPs]
  have hg_res : Integrable g
      (((volume.restrict (Ioo 0 T)).restrict (Ioc s T)).prod (torusMeasure d)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hg.integrableOn
  exact hg_res.integral_prod_right.neg

/-- Boundary residual identity for any pair `(f, g)` satisfying `HasWeakTimeDeriv f g` against an
arbitrary `C¹` periodic test `φ` (without boundary vanishing assumptions). -/
theorem HasWeakTimeDeriv.integral_add_timeDeriv_eq_boundary {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakTimeDeriv (d := d) (T := T) f g) (φ : C1PeriodicTest d) :
    (∫ z, g z * φ.toCylinder z ∂cylinderMeasure d T) +
      (∫ z, f z * φ.timeDeriv z ∂cylinderMeasure d T) =
      (∫ x, canonicalRep T f g (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        ∫ x, canonicalRep T f g (0, x) * φ.toCylinder (0, x) ∂torusMeasure d := by
  have hf_ae := HasWeakTimeDeriv.ae_eq_canonicalRep hT hfg
  have huT_int := integrable_terminalTraceFun hT.le hfg.1 hfg.2.1
  have huT_cyl : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => terminalTraceFun T f g z.2)
      (cylinderMeasure d T) := huT_int.comp_snd (volume.restrict (Ioo 0 T))
  have hP_int := integrable_scalarTerminalPrimitive hT.le hfg.2.1
  have huTφ := integrable_mul_test huT_cyl (φ.timeDeriv_memLp_top T)
  have hPφ := integrable_mul_test hP_int (φ.timeDeriv_memLp_top T)
  have hf_int_eq : (∫ z, f z * φ.timeDeriv z ∂cylinderMeasure d T) =
      (∫ z, terminalTraceFun T f g z.2 * φ.timeDeriv z ∂cylinderMeasure d T) +
        ∫ z, scalarTerminalPrimitive T g z * φ.timeDeriv z ∂cylinderMeasure d T := by
    rw [← integral_add huTφ hPφ]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with z hz
    dsimp [canonicalRep] at hz ⊢
    rw [hz, add_mul]
  have huT_ibp : (∫ z, terminalTraceFun T f g z.2 * φ.timeDeriv z ∂cylinderMeasure d T) =
      (∫ x, terminalTraceFun T f g x * φ.toCylinder (T, x) ∂torusMeasure d) -
        ∫ x, terminalTraceFun T f g x * φ.toCylinder (0, x) ∂torusMeasure d := by
    have hT_int : Integrable (fun x => terminalTraceFun T f g x * φ.toCylinder (T, x))
        (torusMeasure d) := huT_int.mul_of_top_left (φ.slice_memLp_top T)
    have h0_int : Integrable (fun x => terminalTraceFun T f g x * φ.toCylinder (0, x))
        (torusMeasure d) := huT_int.mul_of_top_left (φ.slice_memLp_top 0)
    simp only [cylinderMeasure] at huTφ ⊢
    rw [integral_prod_symm _ huTφ, ← integral_sub hT_int h0_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le]
    have h_cont : Continuous (fun t => φ.timeDeriv (t, x)) := by
      simpa [funext fun t => (φ.hasDerivAt_time x t).deriv] using
        (φ.contDiff_time x).continuous_deriv le_rfl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => φ.hasDerivAt_time x t) (h_cont.intervalIntegrable 0 T)
    rw [hftc, mul_sub]
  have hP_ibp := integral_scalarTerminalPrimitive_timeDeriv hT.le hfg.2.1 φ
  have hP0_int : Integrable (fun x => scalarTerminalPrimitive T g (0, x)) (torusMeasure d) := by
    have h0 := integrable_canonicalRep_slice hT.le hfg.1 hfg.2.1
      (left_mem_Icc.mpr hT.le)
    convert h0.sub huT_int using 1
    ext x
    simp [canonicalRep]
  have h0_split : (∫ x, canonicalRep T f g (0, x) * φ.toCylinder (0, x) ∂torusMeasure d) =
      (∫ x, terminalTraceFun T f g x * φ.toCylinder (0, x) ∂torusMeasure d) +
        ∫ x, scalarTerminalPrimitive T g (0, x) * φ.toCylinder (0, x) ∂torusMeasure d := by
    have h1 : Integrable (fun x => terminalTraceFun T f g x * φ.toCylinder (0, x))
        (torusMeasure d) := huT_int.mul_of_top_left (φ.slice_memLp_top 0)
    have h2 : Integrable (fun x => scalarTerminalPrimitive T g (0, x) * φ.toCylinder (0, x))
        (torusMeasure d) := hP0_int.mul_of_top_left (φ.slice_memLp_top 0)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [canonicalRep]
    ring
  have hT_eq : (∫ x, canonicalRep T f g (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) =
      ∫ x, terminalTraceFun T f g x * φ.toCylinder (T, x) ∂torusMeasure d := by
    simp [canonicalRep_terminal]
  linarith

/-- Against a test `φ` vanishing at `t = 0`, the weak time derivative residual equals the
terminal boundary pairing with `terminalTraceFun T f g`. -/
theorem HasWeakTimeDeriv.integral_add_timeDeriv_of_vanishesAt_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakTimeDeriv (d := d) (T := T) f g)
    (φ : C1PeriodicTest d) (hφ0 : φ.VanishesAt 0) :
    (∫ z, g z * φ.toCylinder z ∂cylinderMeasure d T) +
      (∫ z, f z * φ.timeDeriv z ∂cylinderMeasure d T) =
      ∫ x, terminalTraceFun T f g x * φ.toCylinder (T, x) ∂torusMeasure d := by
  have h := HasWeakTimeDeriv.integral_add_timeDeriv_eq_boundary hT hfg φ
  have h0 : ∀ x, φ.toCylinder (0, x) = 0 := fun x => hφ0 _
  simp only [h0, mul_zero, integral_zero, sub_zero, canonicalRep_terminal] at h
  exact h

/-- For `1 ≤ p`, the Hölder time-increment exponent `1 - p.toReal⁻¹` is nonnegative. -/
theorem one_sub_toReal_inv_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] : 0 ≤ 1 - p.toReal⁻¹ := by
  rw [sub_nonneg]
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp
  · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))

/-- For `1 < p`, the Hölder time-increment exponent `1 - p.toReal⁻¹` is strictly positive. -/
theorem one_sub_toReal_inv_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < 1 - p.toReal⁻¹ := by
  rw [sub_pos]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  · exact inv_lt_one_of_one_lt₀
      (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp)

private lemma restrict_Ioo_restrict_uIoc {T a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    (volume.restrict (Ioo 0 T)).restrict (uIoc a b) = volume.restrict (uIoc a b) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, Measure.restrict_restrict measurableSet_uIoc,
    inter_eq_left.mpr (uIoc_subset_uIcc.trans (Icc_subset_Icc (le_min ha.1 hb.1)
      (max_le ha.2 hb.2)))]

private lemma memLp_uIoc_prod {d : ℕ} {T a b : ℝ} {p : ℝ≥0∞}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    MemLp g p ((volume.restrict (uIoc a b)).prod (torusMeasure d)) := by
  rw [← restrict_Ioo_restrict_uIoc ha hb, Measure.restrict_prod_eq_prod_univ]
  exact hg.restrict _

private lemma eLpNorm_uIoc_prod_le {d : ℕ} {T a b : ℝ} {p : ℝ≥0∞}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (g : ℝ × UnitAddTorus (Fin d) → ℝ) :
    eLpNorm g p ((volume.restrict (uIoc a b)).prod (torusMeasure d)) ≤
      eLpNorm g p (cylinderMeasure d T) := by
  rw [← restrict_Ioo_restrict_uIoc ha hb, Measure.restrict_prod_eq_prod_univ]
  exact eLpNorm_restrict_le _ _ _ _

private lemma aestronglyMeasurable_intervalSlice {d : ℕ} {T a b : ℝ} {p : ℝ≥0∞}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun x => ∫ s in a..b, g (s, x)) (torusMeasure d) := by
  have hg_ab :=
    (memLp_uIoc_prod ha hb hg).aestronglyMeasurable.prod_swap.integral_prod_right'
  rcases le_total a b with hab | hba
  · simpa [intervalIntegral.integral_of_le hab, uIoc_of_le hab] using hg_ab
  · simpa [intervalIntegral.integral_of_ge hba, uIoc_of_ge hba, Pi.neg_def] using hg_ab.neg

private lemma enorm_intervalSlice_le_lintegral {d : ℕ} {a b : ℝ}
    (g : ℝ × UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    ‖∫ s in a..b, g (s, x)‖ₑ ≤ ∫⁻ s, ‖g (s, x)‖ₑ ∂volume.restrict (uIoc a b) := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, ← uIoc_of_le hab]
    exact enorm_integral_le_lintegral_enorm _
  · rw [intervalIntegral.integral_of_ge hba, ← uIoc_of_ge hba, enorm_neg]
    exact enorm_integral_le_lintegral_enorm _

/-- Spatial `L^p` norm bound for the time integral of a cylinder `L^p` function over `[a, b]`
inside `[0, T]`. -/
theorem eLpNorm_intervalSlice_le {d : ℕ} {T a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    eLpNorm (fun x => ∫ s in a..b, g (s, x)) p (torusMeasure d) ≤
      ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹) * eLpNorm g p (cylinderMeasure d T) := by
  let μ_ab : Measure ℝ := volume.restrict (uIoc a b)
  have hμ_ab_univ : μ_ab univ = ENNReal.ofReal |b - a| := by
    simp [μ_ab, Real.volume_uIoc]
  have : Fact (volume (uIoc a b) < ⊤) := ⟨by simp [Real.volume_uIoc]⟩
  have hg_ab : MemLp g p (μ_ab.prod (torusMeasure d)) := memLp_uIoc_prod ha hb hg
  have hslice_meas := aestronglyMeasurable_intervalSlice ha hb hg
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain rfl | hp_top := eq_or_ne p ⊤
  · have h_ae : ∀ᵐ z ∂(μ_ab.prod (torusMeasure d)),
        ‖g z‖ₑ ≤ eLpNorm g ⊤ (μ_ab.prod (torusMeasure d)) := by
      rw [eLpNorm_exponent_top hg_ab.aestronglyMeasurable]
      exact enorm_ae_le_eLpNormEssSup g _
    have h_ae_swap : ∀ᵐ x ∂torusMeasure d, ∀ᵐ s ∂μ_ab,
        ‖g (s, x)‖ₑ ≤ eLpNorm g ⊤ (μ_ab.prod (torusMeasure d)) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_ae)
    have hbound : ∀ᵐ x ∂torusMeasure d,
        ‖∫ s in a..b, g (s, x)‖ₑ ≤
          ENNReal.ofReal |b - a| * eLpNorm g ⊤ (μ_ab.prod (torusMeasure d)) := by
      filter_upwards [h_ae_swap] with x hx
      calc
        ‖∫ s in a..b, g (s, x)‖ₑ ≤ ∫⁻ s, ‖g (s, x)‖ₑ ∂μ_ab :=
          enorm_intervalSlice_le_lintegral g x
        _ ≤ ∫⁻ _s, eLpNorm g ⊤ (μ_ab.prod (torusMeasure d)) ∂μ_ab :=
          lintegral_mono_ae hx
        _ = ENNReal.ofReal |b - a| * eLpNorm g ⊤ (μ_ab.prod (torusMeasure d)) := by
          rw [lintegral_const, hμ_ab_univ, mul_comm]
    have he := eLpNorm_le_of_ae_enorm_bound (p := ⊤) hslice_meas hbound
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, smul_eq_mul, mul_one,
      sub_zero, ENNReal.rpow_one] at he ⊢
    exact he.trans (mul_le_mul_right (eLpNorm_uIoc_prod_le ha hb g) _)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hg_int : Integrable g (μ_ab.prod (torusMeasure d)) := hg_ab.integrable (Fact.out : 1 ≤ p)
    have h_ae_x : ∀ᵐ x ∂torusMeasure d,
        ‖∫ s in a..b, g (s, x)‖ₑ ^ p.toReal ≤
          (ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            ∫⁻ s, ‖g (s, x)‖ₑ ^ p.toReal ∂μ_ab := by
      filter_upwards [hg_int.prod_left_ae] with x hx
      have h1 : ‖∫ s in a..b, g (s, x)‖ₑ ≤ eLpNorm (fun s => g (s, x)) 1 μ_ab := by
        rw [eLpNorm_one_eq_lintegral_enorm hx.aestronglyMeasurable]
        exact enorm_intervalSlice_le_lintegral g x
      have h2 :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hx.aestronglyMeasurable
      simp only [ENNReal.toReal_one, div_one, one_div, hμ_ab_univ] at h2
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hx.aestronglyMeasurable,
        one_div] at h2
      have h3 : ‖∫ s in a..b, g (s, x)‖ₑ ≤
          ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹) *
            (∫⁻ s, ‖g (s, x)‖ₑ ^ p.toReal ∂μ_ab) ^ p.toReal⁻¹ := by
        rw [mul_comm]
        exact h1.trans h2
      calc
        ‖∫ s in a..b, g (s, x)‖ₑ ^ p.toReal ≤
            (ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹) *
              (∫⁻ s, ‖g (s, x)‖ₑ ^ p.toReal ∂μ_ab) ^ p.toReal⁻¹) ^ p.toReal :=
          ENNReal.rpow_le_rpow h3 hp_pos.le
        _ = (ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            ∫⁻ s, ‖g (s, x)‖ₑ ^ p.toReal ∂μ_ab := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.rpow_inv_rpow hp_pos.ne']
    have h_int_le := lintegral_mono_ae h_ae_x
    have h_prod_meas : AEMeasurable (fun z : ℝ × UnitAddTorus (Fin d) => ‖g z‖ₑ ^ p.toReal)
        (μ_ab.prod (torusMeasure d)) :=
      hg_ab.aestronglyMeasurable.enorm.pow_const p.toReal
    rw [lintegral_const_mul'' _ h_prod_meas.lintegral_prod_left,
      ← lintegral_prod_symm _ h_prod_meas] at h_int_le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hslice_meas, one_div]
    calc
      (∫⁻ x, ‖∫ s in a..b, g (s, x)‖ₑ ^ p.toReal ∂torusMeasure d) ^ p.toReal⁻¹ ≤
          ((ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂μ_ab.prod (torusMeasure d)) ^ p.toReal⁻¹ :=
        ENNReal.rpow_le_rpow h_int_le (inv_nonneg.mpr hp_pos.le)
      _ = ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹) *
          eLpNorm g p (μ_ab.prod (torusMeasure d)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le),
          ENNReal.rpow_rpow_inv hp_pos.ne',
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hg_ab.aestronglyMeasurable, one_div]
      _ ≤ ENNReal.ofReal |b - a| ^ (1 - p.toReal⁻¹) * eLpNorm g p (cylinderMeasure d T) :=
        mul_le_mul_right (eLpNorm_uIoc_prod_le ha hb g) _

/-- The time integral over `[a, b] ⊆ [0, T]` of a cylinder `L^p` function belongs to spatial
`L^p(𝕋^d)`. -/
theorem memLp_intervalSlice {d : ℕ} {T a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    MemLp (fun x => ∫ s in a..b, g (s, x)) p (torusMeasure d) := by
  rw [MemLp]
  exact (eLpNorm_intervalSlice_le ha hb hg).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_sub_toReal_inv_nonneg p) ENNReal.ofReal_ne_top)
    hg.eLpNorm_lt_top)

/-- Spatial `L¹` increment bound for the time integral of an integrable cylinder function. -/
theorem eLpNorm_one_intervalSlice_le {d : ℕ} {T a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : Integrable g (cylinderMeasure d T)) :
    eLpNorm (fun x => ∫ s in a..b, g (s, x)) 1 (torusMeasure d) ≤
      ENNReal.ofReal |∫ s in a..b, ∫ x, ‖g (s, x)‖ ∂torusMeasure d| := by
  let μ_ab : Measure ℝ := volume.restrict (uIoc a b)
  have : Fact (volume (uIoc a b) < ⊤) := ⟨by simp [Real.volume_uIoc]⟩
  have hg_lp : MemLp g 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hg
  have hg_ab : Integrable g (μ_ab.prod (torusMeasure d)) :=
    memLp_one_iff_integrable.mp (memLp_uIoc_prod ha hb hg_lp)
  have hslice_meas := aestronglyMeasurable_intervalSlice ha hb hg_lp
  rw [eLpNorm_one_eq_lintegral_enorm hslice_meas]
  calc
    (∫⁻ x, ‖∫ s in a..b, g (s, x)‖ₑ ∂torusMeasure d) ≤
        ∫⁻ x, ∫⁻ s, ‖g (s, x)‖ₑ ∂μ_ab ∂torusMeasure d :=
      lintegral_mono fun x => enorm_intervalSlice_le_lintegral g x
    _ = ∫⁻ z, ‖g z‖ₑ ∂(μ_ab.prod (torusMeasure d)) := by
      rw [← lintegral_prod_symm _ hg_ab.aestronglyMeasurable.enorm]
    _ = ENNReal.ofReal (∫ z, ‖g z‖ ∂(μ_ab.prod (torusMeasure d))) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm hg_ab]
    _ = ENNReal.ofReal |∫ s in a..b, ∫ x, ‖g (s, x)‖ ∂torusMeasure d| := by
      congr 1
      rw [integral_prod _ hg_ab.norm]
      have h_nonneg : ∀ s, 0 ≤ ∫ x, ‖g (s, x)‖ ∂torusMeasure d :=
        fun s => integral_nonneg fun x => norm_nonneg _
      rcases le_total a b with hab | hba
      · rw [intervalIntegral.integral_of_le hab,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ => h_nonneg s)]
        simp [μ_ab, uIoc_of_le hab]
      · rw [intervalIntegral.integral_of_ge hba, abs_neg,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ => h_nonneg s)]
        simp [μ_ab, uIoc_of_ge hba]

private lemma eLpNorm_comp_snd_cylinder_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {f : UnitAddTorus (Fin d) → ℝ} (hf : AEStronglyMeasurable f (torusMeasure d)) :
    eLpNorm (f ∘ Prod.snd) p (cylinderMeasure d T) ≤
      ENNReal.ofReal T ^ p.toReal⁻¹ * eLpNorm f p (torusMeasure d) := by
  rcases le_or_gt T 0 with hT | hT
  · have hcyl : cylinderMeasure d T = 0 := by
      simp [cylinderMeasure, Ioo_eq_empty_of_le hT]
    simp [hcyl]
  · have hmap : AEStronglyMeasurable f (Measure.map Prod.snd (cylinderMeasure d T)) := by
      rw [cylinderMeasure, Measure.map_snd_prod]
      exact hf.smul_measure _
    have hc : (volume.restrict (Ioo 0 T)) univ ≠ 0 := by
      simp [Real.volume_Ioo, sub_zero, hT]
    rw [← eLpNorm_map_measure hmap measurable_snd.aemeasurable, cylinderMeasure,
      Measure.map_snd_prod, eLpNorm_smul_measure_of_ne_zero hc]
    simp [Real.volume_Ioo, sub_zero, smul_eq_mul]

/-- Cylinder `L^p` Poincaré bound for the scalar terminal primitive with constant `T`. -/
theorem eLpNorm_scalarTerminalPrimitive_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    eLpNorm (scalarTerminalPrimitive T g) p (cylinderMeasure d T) ≤
      ENNReal.ofReal T * eLpNorm g p (cylinderMeasure d T) := by
  have hg_int : Integrable g (cylinderMeasure d T) := hg.integrable (Fact.out : 1 ≤ p)
  have hP_meas := (integrable_scalarTerminalPrimitive hT hg_int).aestronglyMeasurable
  let H : UnitAddTorus (Fin d) → ℝ := fun x => ∫ s in (0 : ℝ)..T, ‖g (s, x)‖
  have hH_meas : AEStronglyMeasurable H (torusMeasure d) :=
    aestronglyMeasurable_intervalSlice (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hg.norm
  have h_ae : ∀ᵐ z ∂cylinderMeasure d T,
      ‖scalarTerminalPrimitive T g z‖ ≤ ‖(H ∘ Prod.snd) z‖ := by
    have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hx : ∀ᵐ z ∂cylinderMeasure d T,
        Integrable (fun s => g (s, z.2)) (volume.restrict (Ioo 0 T)) :=
      Measure.quasiMeasurePreserving_snd.ae hg_int.prod_left_ae
    filter_upwards [ht, hx] with z hz hgx
    have h1 := norm_scalarTerminalPrimitive_le (Ioo_subset_Icc_self hz) hgx
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT] at h1
    exact h1.trans (le_abs_self (H z.2))
  calc
    eLpNorm (scalarTerminalPrimitive T g) p (cylinderMeasure d T) ≤
        eLpNorm (H ∘ Prod.snd) p (cylinderMeasure d T) :=
      eLpNorm_mono_ae hP_meas h_ae
    _ ≤ ENNReal.ofReal T ^ p.toReal⁻¹ * eLpNorm H p (torusMeasure d) :=
      eLpNorm_comp_snd_cylinder_le hH_meas
    _ ≤ ENNReal.ofReal T ^ p.toReal⁻¹ *
        (ENNReal.ofReal |T - 0| ^ (1 - p.toReal⁻¹) *
          eLpNorm (fun z => ‖g z‖) p (cylinderMeasure d T)) :=
      mul_le_mul_right
        (eLpNorm_intervalSlice_le (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hg.norm) _
    _ = ENNReal.ofReal T * eLpNorm g p (cylinderMeasure d T) := by
      rw [sub_zero, abs_of_nonneg hT, eLpNorm_norm g hg.aestronglyMeasurable, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (one_sub_toReal_inv_nonneg p),
        add_sub_cancel, ENNReal.rpow_one]

/-- The scalar terminal primitive of a cylinder `L^p` function belongs to `L^p` on the cylinder. -/
theorem memLp_scalarTerminalPrimitive {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : ℝ × UnitAddTorus (Fin d) → ℝ} (hg : MemLp g p (cylinderMeasure d T)) :
    MemLp (scalarTerminalPrimitive T g) p (cylinderMeasure d T) := by
  rw [MemLp]
  exact (eLpNorm_scalarTerminalPrimitive_le hT hg).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- Spatial `L^p` norm bound for the time mean of a cylinder `L^p` function. -/
theorem eLpNorm_timeMean_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    eLpNorm (timeMean T f) p (torusMeasure d) ≤
      ENNReal.ofReal T⁻¹ * ENNReal.ofReal T ^ (1 - p.toReal⁻¹) *
        eLpNorm f p (cylinderMeasure d T) := by
  have h_eq : timeMean T f = T⁻¹ • fun x => ∫ s in (0 : ℝ)..T, f (s, x) := by
    ext x
    simp [timeMean, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  rw [h_eq, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hT), mul_assoc]
  refine mul_le_mul_right ?_ _
  simpa [sub_zero, abs_of_nonneg hT] using
    eLpNorm_intervalSlice_le (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hf

/-- The time mean of a cylinder `L^p` function belongs to `L^p(𝕋^d)`. -/
theorem memLp_timeMean {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (timeMean T f) p (torusMeasure d) := by
  rw [MemLp]
  refine (eLpNorm_timeMean_le hT hf).trans_lt (ENNReal.mul_lt_top ?_ hf.eLpNorm_lt_top)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_sub_toReal_inv_nonneg p) ENNReal.ofReal_ne_top)

/-- The reconstructed terminal trace belongs to `L^p(𝕋^d)` when `f, g ∈ L^p` on the cylinder. -/
theorem memLp_terminalTraceFun {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T)) :
    MemLp (terminalTraceFun T f g) p (torusMeasure d) :=
  memLp_timeMean hT (hf.sub (memLp_scalarTerminalPrimitive hT hg))

/-- Spatial `L^p` bound for the reconstructed terminal trace `terminalTraceFun T f g`. -/
theorem eLpNorm_terminalTraceFun_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T)) :
    eLpNorm (terminalTraceFun T f g) p (torusMeasure d) ≤
      ENNReal.ofReal T⁻¹ * ENNReal.ofReal T ^ (1 - p.toReal⁻¹) *
        (eLpNorm f p (cylinderMeasure d T) +
          ENNReal.ofReal T * eLpNorm g p (cylinderMeasure d T)) := by
  have hP := memLp_scalarTerminalPrimitive hT hg
  refine (eLpNorm_timeMean_le hT (hf.sub hP)).trans ?_
  refine mul_le_mul_right ?_ _
  exact (eLpNorm_sub_le (Fact.out : 1 ≤ p)).trans
    (add_le_add_right (eLpNorm_scalarTerminalPrimitive_le hT hg) _)

/-- Every slice `x ↦ canonicalRep T f g (s, x)` for `s ∈ Icc 0 T` belongs to `L^p(𝕋^d)`. -/
theorem memLp_canonicalRep_slice {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    MemLp (fun x => canonicalRep T f g (s, x)) p (torusMeasure d) := by
  have hsub := (memLp_terminalTraceFun hT hf hg).sub
    (memLp_intervalSlice hs (right_mem_Icc.mpr hT) hg)
  convert hsub using 1
  ext x
  simp [canonicalRep, scalarTerminalPrimitive, sub_eq_add_neg]

/-- Spatial `L^p` bound for `x ↦ canonicalRep T f g (s, x)` on `[0, T]`. -/
theorem eLpNorm_canonicalRep_slice_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (_hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    eLpNorm (fun x => canonicalRep T f g (s, x)) p (torusMeasure d) ≤
      eLpNorm (terminalTraceFun T f g) p (torusMeasure d) +
        ENNReal.ofReal T ^ (1 - p.toReal⁻¹) * eLpNorm g p (cylinderMeasure d T) := by
  have h_eq : (fun x => canonicalRep T f g (s, x)) =
      terminalTraceFun T f g - fun x => ∫ r in s..T, g (r, x) := by
    ext x
    simp [canonicalRep, scalarTerminalPrimitive, sub_eq_add_neg]
  rw [h_eq]
  refine (eLpNorm_sub_le (Fact.out : 1 ≤ p)).trans (add_le_add_right ?_ _)
  refine (eLpNorm_intervalSlice_le hs (right_mem_Icc.mpr hT) hg).trans ?_
  refine mul_le_mul_left ?_ _
  refine ENNReal.rpow_le_rpow ?_ (one_sub_toReal_inv_nonneg p)
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith [hs.1]

/-- Canonical curve `ℝ → SpatialLp d p` reconstructed from `f, g ∈ L^p((0, T) × 𝕋^d)`, agreeing on
`[0, T]` with the slices of `canonicalRep T f g` and vanishing outside `[0, T]`. -/
def canonicalTimeRep {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    (s : ℝ) : SpatialLp d p :=
  if hs : s ∈ Icc 0 T then
    (memLp_canonicalRep_slice hT hf hg hs).toLp (fun x => canonicalRep T f g (s, x))
  else 0

theorem canonicalTimeRep_of_mem {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    canonicalTimeRep hT hf hg s =
      (memLp_canonicalRep_slice hT hf hg hs).toLp (fun x => canonicalRep T f g (s, x)) := by
  simp [canonicalTimeRep, hs]

theorem canonicalTimeRep_terminal {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T)) :
    canonicalTimeRep hT hf hg T =
      (memLp_terminalTraceFun hT hf hg).toLp (terminalTraceFun T f g) := by
  rw [canonicalTimeRep_of_mem hT hf hg (right_mem_Icc.mpr hT)]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
  exact canonicalRep_terminal T f g x

/-- On `[0, T]`, increments of `canonicalTimeRep` are given by the spatial `L^p` classes of the
interval integrals of `g`. -/
theorem canonicalTimeRep_sub {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    canonicalTimeRep hT hf hg t - canonicalTimeRep hT hf hg s =
      (memLp_intervalSlice hs ht hg).toLp (fun x => ∫ r in s..t, g (r, x)) := by
  rw [canonicalTimeRep_of_mem hT hf hg ht, canonicalTimeRep_of_mem hT hf hg hs,
    ← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ ?_
  have hg_int : Integrable g (cylinderMeasure d T) := hg.integrable (Fact.out : 1 ≤ p)
  filter_upwards [ae_intervalIntegrable_of_integrable hT hg_int] with x ⟨_, hgx_iv⟩
  have hs_u : s ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
  have ht_u : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
  have hst := hgx_iv.mono_set (uIcc_subset_uIcc hs_u ht_u)
  have h_adj := intervalIntegral.integral_add_adjacent_intervals hst
    (hgx_iv.mono_set (uIcc_subset_uIcc ht_u right_mem_uIcc))
  dsimp [canonicalRep, scalarTerminalPrimitive]
  linarith

/-- Hölder increment bound on `[0, T]` for `canonicalTimeRep`. -/
theorem norm_canonicalTimeRep_sub_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖canonicalTimeRep hT hf hg t - canonicalTimeRep hT hf hg s‖ ≤
      |t - s| ^ (1 - p.toReal⁻¹) * ‖hg.toLp g‖ := by
  rw [canonicalTimeRep_sub hT hf hg hs ht, Lp.norm_toLp, Lp.norm_toLp]
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (one_sub_toReal_inv_nonneg p) ENNReal.ofReal_ne_top).ne
      hg.eLpNorm_ne_top)
    (eLpNorm_intervalSlice_le hs ht hg)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)] at h1

/-- Integral increment bound in `L¹` on `[0, T]` for `canonicalTimeRep`. -/
theorem norm_canonicalTimeRep_sub_le_one {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 1 (cylinderMeasure d T)) (hg : MemLp g 1 (cylinderMeasure d T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖canonicalTimeRep hT hf hg t - canonicalTimeRep hT hf hg s‖ ≤
      |∫ r in s..t, ∫ x, ‖g (r, x)‖ ∂torusMeasure d| := by
  rw [canonicalTimeRep_sub hT hf hg hs ht, Lp.norm_toLp]
  have hg_int : Integrable g (cylinderMeasure d T) := memLp_one_iff_integrable.mp hg
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_one_intervalSlice_le hs ht hg_int)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1

/-- Uniform slice norm bound on `[0, T]` for `canonicalTimeRep` in terms of the cylinder `L^p`
norms of `f` and `g`. -/
theorem norm_canonicalTimeRep_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖canonicalTimeRep hT hf hg s‖ ≤
      T⁻¹ * T ^ (1 - p.toReal⁻¹) * ‖hf.toLp f‖ +
        (T⁻¹ * T ^ (1 - p.toReal⁻¹) * T + T ^ (1 - p.toReal⁻¹)) * ‖hg.toLp g‖ := by
  rw [canonicalTimeRep_of_mem hT hf hg hs, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp]
  have hr := one_sub_toReal_inv_nonneg p
  have h_le := (eLpNorm_canonicalRep_slice_le hT hf hg hs).trans
    (add_le_add_left (eLpNorm_terminalTraceFun_le hT hf hg) _)
  have h_fin : ENNReal.ofReal T⁻¹ * ENNReal.ofReal T ^ (1 - p.toReal⁻¹) *
      (eLpNorm f p (cylinderMeasure d T) + ENNReal.ofReal T * eLpNorm g p (cylinderMeasure d T)) +
      ENNReal.ofReal T ^ (1 - p.toReal⁻¹) * eLpNorm g p (cylinderMeasure d T) ≠ ⊤ := by
    have : ENNReal.ofReal T ^ (1 - p.toReal⁻¹) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hr ENNReal.ofReal_ne_top
    have := hf.eLpNorm_lt_top
    have := hg.eLpNorm_lt_top
    finiteness
  have h_toReal := ENNReal.toReal_mono h_fin h_le
  have : ENNReal.ofReal T ^ (1 - p.toReal⁻¹) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hr ENNReal.ofReal_ne_top
  have := hf.eLpNorm_lt_top
  have := hg.eLpNorm_lt_top
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h_toReal
  repeat rw [ENNReal.toReal_mul] at h_toReal
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h_toReal
  repeat rw [ENNReal.toReal_mul] at h_toReal
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (inv_nonneg.mpr hT),
    ENNReal.toReal_ofReal hT] at h_toReal
  linarith

/-- The canonical time representative varies continuously on `[0, T]` with values in
`SpatialLp d p`. -/
theorem continuousOn_canonicalTimeRep {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T)) :
    ContinuousOn (canonicalTimeRep hT hf hg) (Icc 0 T) := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp
  · let G : ℝ → ℝ := fun r => ∫ x, ‖g (r, x)‖ ∂torusMeasure d
    have hg_int : Integrable g (cylinderMeasure d T) := memLp_one_iff_integrable.mp hg
    have hG_int : IntegrableOn G (Ioo 0 T) volume := hg_int.norm.integral_prod_left
    have hG_iv : IntervalIntegrable G volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hG_int
    have hprim_cont : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, G r) (Icc 0 T) := by
      simpa [uIcc_of_le hT] using
        (hG_iv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousOn_iff.mp hprim_cont s hs ε hε
    refine ⟨δ, hδ, fun t ht hts => ?_⟩
    rw [dist_eq_norm]
    have h_sub : ∫ r in s..t, G r = (∫ r in (0 : ℝ)..t, G r) - ∫ r in (0 : ℝ)..s, G r := by
      have hs_u : s ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
      have ht_u : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
      have h0s := hG_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc hs_u)
      have hst := hG_iv.mono_set (uIcc_subset_uIcc hs_u ht_u)
      linarith [intervalIntegral.integral_add_adjacent_intervals h0s hst]
    calc
      ‖canonicalTimeRep hT hf hg t - canonicalTimeRep hT hf hg s‖ ≤ |∫ r in s..t, G r| :=
        norm_canonicalTimeRep_sub_le_one hT hf hg hs ht
      _ = dist (∫ r in (0 : ℝ)..t, G r) (∫ r in (0 : ℝ)..s, G r) := by
        rw [h_sub, Real.dist_eq]
      _ < ε := hδ_ball t ht hts
  · have hexp_pos : 0 < 1 - p.toReal⁻¹ := one_sub_toReal_inv_pos hp
    intro s hs
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h_zero : Tendsto (fun t : ℝ => |t - s| ^ (1 - p.toReal⁻¹) * ‖hg.toLp g‖)
        (𝓝[Icc 0 T] s) (𝓝 0) := by
      have h_cont : Continuous (fun t : ℝ => |t - s| ^ (1 - p.toReal⁻¹) * ‖hg.toLp g‖) :=
        ((continuous_id.sub continuous_const).abs.rpow_const
          (fun _ => Or.inr hexp_pos.le)).mul continuous_const
      convert h_cont.continuousWithinAt.tendsto using 2
      simp [Real.zero_rpow hexp_pos.ne']
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h_zero
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_canonicalTimeRep_sub_le hT hf hg hs ht

/-- Any cylinder `L^p` pair `(f, g)` satisfying `HasWeakTimeDeriv f g` on `(0, T) × 𝕋^d` with
`0 < T` has `canonicalTimeRep` as a continuous `SpatialLp d p`-valued time representative. -/
theorem HasWeakTimeDeriv.isTimeRepresentative_canonicalTimeRep {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T)) (hg : MemLp g p (cylinderMeasure d T))
    (hfg : HasWeakTimeDeriv (d := d) (T := T) f g) :
    IsTimeRepresentative (hf.toLp f) (canonicalTimeRep hT.le hf hg) := by
  refine ⟨continuousOn_canonicalTimeRep hT.le hf hg, ?_⟩
  have hf_ae : canonicalRep T f g =ᵐ[cylinderMeasure d T] (hf.toLp f : _ → ℝ) :=
    (HasWeakTimeDeriv.ae_eq_canonicalRep hT hfg).symm.trans (MemLp.coeFn_toLp hf).symm
  filter_upwards [Measure.ae_ae_of_ae_prod hf_ae,
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [canonicalTimeRep_of_mem hT.le hf hg (Ioo_subset_Icc_self ht_mem)]
  exact (MemLp.coeFn_toLp _).trans ht

end
end AnalysisBase.Sobolev.CylinderRepresentative
