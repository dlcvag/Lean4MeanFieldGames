/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderRepresentative
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusKernel

/-!
# Smoothing and weak spatial slices on the cylinder

Shared machinery for cylinder Rellich compactness: weak spatial derivatives on almost every
slice, normalized time and torus kernels, space-time smoothing, and its pointwise time error.
The kernel and slice declarations are moved from `CylinderRellich` unchanged. The finite-net
argument uses a uniform bound to cover every exponent, including infinity. All declarations
live in `AnalysisBase.Sobolev` for use by both finite and infinite exponent arguments.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderRepresentative

namespace AnalysisBase.Sobolev

noncomputable section

/-- A cylinder weak spatial derivative satisfies each smooth test identity on almost every slice. -/
theorem ae_integral_smoothPeriodic_of_hasWeakSpaceDeriv {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (d := d) (T := T) i f g) (ψ : SmoothPeriodic d) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x, g (t, x) * ψ.toTorus x ∂torusMeasure d) +
        (∫ x, f (t, x) * ψ.derivToTorus i x ∂torusMeasure d) = 0 := by
  let F : ℝ → ℝ := fun t => (∫ x, g (t, x) * ψ.toTorus x ∂torusMeasure d) +
    (∫ x, f (t, x) * ψ.derivToTorus i x ∂torusMeasure d)
  have hgψ : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => g z * ψ.toTorus z.2)
      (cylinderMeasure d T) := integrable_mul_test h.2.1
    (continuous_comp_cylinderSection_memLp_top (ψ.smooth.continuous.comp continuous_snd))
  have hfdψ : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => f z * ψ.derivToTorus i z.2)
      (cylinderMeasure d T) := integrable_mul_test h.1
    (continuous_comp_cylinderSection_memLp_top ((ψ.continuous_partialDeriv i).comp continuous_snd))
  have hF_int : Integrable F (volume.restrict (Ioo 0 T)) :=
    hgψ.integral_prod_left.add hfdψ.integral_prod_left
  have hz := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
    (hF_int.locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
    fun η hη_smooth hη_supp _ => by
      have hη1 : ContDiff ℝ 1 η := hη_smooth.of_le (by simp)
      rcases hη_supp.exists_bound_of_continuous hη_smooth.continuous with ⟨C, hC⟩
      have hη_meas : AEStronglyMeasurable (fun z : ℝ × UnitAddTorus (Fin d) => η z.1)
          (cylinderMeasure d T) := (hη_smooth.continuous.comp continuous_fst).aestronglyMeasurable
      have hηgψ := hgψ.bdd_mul hη_meas (Eventually.of_forall fun z => hC z.1)
      have hηfdψ := hfdψ.bdd_mul hη_meas (Eventually.of_forall fun z => hC z.1)
      have h1 : ∫ t in Ioo 0 T, η t * (∫ x, g (t, x) * ψ.toTorus x ∂torusMeasure d) =
          ∫ z, g z * (C1PeriodicTest.separated η hη1 ψ).toCylinder z ∂cylinderMeasure d T := by
        rw [show (fun t => η t * ∫ x, g (t, x) * ψ.toTorus x ∂torusMeasure d) =
            fun t => ∫ x, η t * (g (t, x) * ψ.toTorus x) ∂torusMeasure d by
          ext t; simp [← integral_const_mul], ← integral_prod _ hηgψ]
        exact integral_congr_ae (Eventually.of_forall fun z => by
          simp [C1PeriodicTest.separated_toCylinder]; ring)
      have h2 : ∫ t in Ioo 0 T, η t * (∫ x, f (t, x) * ψ.derivToTorus i x ∂torusMeasure d) =
          ∫ z, f z * (C1PeriodicTest.separated η hη1 ψ).spaceDeriv i z ∂cylinderMeasure d T := by
        rw [show (fun t => η t * ∫ x, f (t, x) * ψ.derivToTorus i x ∂torusMeasure d) =
            fun t => ∫ x, η t * (f (t, x) * ψ.derivToTorus i x) ∂torusMeasure d by
          ext t; simp [← integral_const_mul], ← integral_prod _ hηfdψ]
        exact integral_congr_ae (Eventually.of_forall fun z => by
          simp [C1PeriodicTest.separated_spaceDeriv]; ring)
      rw [show (fun t => η t • F t) = (fun t => η t * (∫ x, g (t, x) * ψ.toTorus x ∂torusMeasure d)
          + η t * (∫ x, f (t, x) * ψ.derivToTorus i x ∂torusMeasure d)) by
        ext t; simp [F, smul_eq_mul, mul_add], integral_add
        (hgψ.integral_prod_left.bdd_mul hη_smooth.continuous.aestronglyMeasurable
          (Eventually.of_forall hC))
        (hfdψ.integral_prod_left.bdd_mul hη_smooth.continuous.aestronglyMeasurable
          (Eventually.of_forall hC)), h1, h2, h.2.2 (C1PeriodicTest.separated η hη1 ψ),
        neg_add_cancel]
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem using ht ht_mem

/-- Cylinder weak spatial derivatives restrict to torus weak derivatives
on almost every time slice. -/
theorem ae_hasWeakDeriv_of_hasWeakSpaceDeriv {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (d := d) (T := T) i f g) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasWeakDeriv i (fun x => f (t, x)) (fun x => g (t, x)) := by
  have : IsSeparable (torusMeasure d) := isSeparable_of_sigmaFinite (torusMeasure d)
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 1 (torusMeasure d)) := Lp.SecondCountableTopology
  let E := Lp ℝ 1 (torusMeasure d) × Lp ℝ 1 (torusMeasure d)
  let L (ψ : SmoothPeriodic d) : E →L[ℝ] ℝ :=
    (Torus.testPairing (p := 1) ψ.toTorus_memLp_top).comp (ContinuousLinearMap.snd ℝ _ _) +
      (Torus.testPairing (p := 1) (ψ.derivToTorus_memLp_top i)).comp (ContinuousLinearMap.fst ℝ _ _)
  let s (ψ : SmoothPeriodic d) : Set E := {p : E | L ψ p ≠ 0}
  obtain ⟨B, hB_count, hB_eq⟩ := TopologicalSpace.isOpen_iUnion_countable s
    (fun ψ => isOpen_ne.preimage (L ψ).continuous)
  have hB_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ ∈ B,
      (∫ x, g (t, x) * ψ.toTorus x ∂torusMeasure d) +
        (∫ x, f (t, x) * ψ.derivToTorus i x ∂torusMeasure d) = 0 :=
    (ae_ball_iff hB_count).mpr fun ψ _ => ae_integral_smoothPeriodic_of_hasWeakSpaceDeriv h ψ
  filter_upwards [h.1.prod_right_ae, h.2.1.prod_right_ae, hB_ae] with t hft hgt htB
  refine Torus.hasWeakDeriv_of_integral_eq hft hgt fun ψ => ?_
  let pt : E := ((memLp_one_iff_integrable.mpr hft).toLp (fun x => f (t, x)),
    (memLp_one_iff_integrable.mpr hgt).toLp (fun x => g (t, x)))
  have hL_apply (φ : SmoothPeriodic d) : L φ pt =
      (∫ x, g (t, x) * φ.toTorus x ∂torusMeasure d) +
        (∫ x, f (t, x) * φ.derivToTorus i x ∂torusMeasure d) := by
    change Torus.testPairing φ.toTorus_memLp_top pt.2 +
      Torus.testPairing (φ.derivToTorus_memLp_top i) pt.1 = _
    rw [Torus.testPairing_apply, Torus.testPairing_apply]
    exact congrArg₂ (· + ·)
      (integral_congr_ae ((MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hgt)).mul (ae_eq_refl _)))
      (integral_congr_ae ((MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hft)).mul (ae_eq_refl _)))
  have hnot_mem : pt ∉ ⋃ φ, s φ := by
    rw [← hB_eq]
    simp only [mem_iUnion, exists_prop, not_exists, not_and, s, mem_ofPred_eq, not_not]
    intro φ hφ; rw [hL_apply]; exact htB φ hφ
  have hL0 : L ψ pt = 0 := by by_contra hne; exact hnot_mem (mem_iUnion.mpr ⟨ψ, hne⟩)
  rw [hL_apply] at hL0; exact eq_neg_of_add_eq_zero_left hL0

/-- The bump underlying time smoothing has radii proportional to the cylinder length. -/
noncomputable def timeBump (T θ : ℝ) (hT : 0 < T) (hθ : 0 < θ) : ContDiffBump (0 : ℝ) :=
  ⟨θ * T / 8, θ * T / 4, by positivity, by have : 0 < θ * T := mul_pos hθ hT; linarith⟩

/-- Time smoothing kernel centered inside the time interval. -/
noncomputable def timeKernel (T θ : ℝ) (hT : 0 < T) (hθ : 0 < θ) (t s : ℝ) : ℝ :=
  (timeBump T θ hT hθ).normed volume (s - ((1 - θ) * t + θ * (T / 2)))

/-- The time smoothing kernel is jointly continuous. -/
theorem continuous_timeKernel {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) :
    Continuous (Function.uncurry (timeKernel T θ hT hθ)) :=
  (timeBump T θ hT hθ).continuous_normed.comp
    (continuous_snd.sub ((continuous_const.mul continuous_fst).add continuous_const))

/-- The time smoothing kernel is nonnegative. -/
theorem timeKernel_nonneg {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (t s : ℝ) :
    0 ≤ timeKernel T θ hT hθ t s := (timeBump T θ hT hθ).nonneg_normed _

/-- The time kernel stays inside the cylinder and close to its time argument. -/
theorem timeKernel_support {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (h_ne : timeKernel T θ hT hθ t s ≠ 0) :
    s ∈ Ioo 0 T ∧ |s - t| ≤ θ * T := by
  have hmem : s - ((1 - θ) * t + θ * (T / 2)) ∈
      Function.support ((timeBump T θ hT hθ).normed volume) := h_ne
  rw [(timeBump T θ hT hθ).support_normed_eq, Metric.mem_ball, dist_zero_right,
    Real.norm_eq_abs] at hmem
  change |s - ((1 - θ) * t + θ * (T / 2))| < θ * T / 4 at hmem
  have habs := abs_lt.mp hmem
  have h1 : 0 ≤ (1 - θ) * t := mul_nonneg (by linarith) ht.1
  have h2 : (1 - θ) * t ≤ (1 - θ) * T := mul_le_mul_of_nonneg_left ht.2 (by linarith)
  have h3 : θ * t ≤ θ * T := mul_le_mul_of_nonneg_left ht.2 hθ.le
  have h4 : 0 ≤ θ * t := mul_nonneg hθ.le ht.1
  exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The time kernel has unit mass on the time interval. -/
theorem integral_timeKernel {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ s in Ioo 0 T, timeKernel T θ hT hθ t s = 1 := by
  have h_eq : ∫ s in Ioo 0 T, timeKernel T θ hT hθ t s = ∫ s : ℝ, timeKernel T θ hT hθ t s := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    by_contra hne; exact hs (timeKernel_support hT hθ hθ_le ht hne).1
  rw [h_eq]; unfold timeKernel
  rw [integral_sub_right_eq_self fun u => (timeBump T θ hT hθ).normed volume u]
  exact (timeBump T θ hT hθ).integral_normed

/-- Time smoothing of a cylinder function against a kernel. -/
noncomputable def timeSmooth {d : ℕ} (T : ℝ) (w : ℝ → ℝ → ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  ∫ s in Ioo 0 T, w z.1 s * f (s, z.2)

/-- Time smoothing of an integrable cylinder function is measurable. -/
theorem aestronglyMeasurable_timeSmooth {d : ℕ} {T : ℝ} {w : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w))
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (timeSmooth T w f) (cylinderMeasure d T) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × (ℝ × UnitAddTorus (Fin d)) => (p.1, p.2.2))
      (μT.prod (cylinderMeasure d T)) (cylinderMeasure d T) := by
    unfold cylinderMeasure
    exact (MeasurePreserving.id μT).quasiMeasurePreserving.prodMap
      Measure.quasiMeasurePreserving_snd
  have hf_meas : AEStronglyMeasurable (fun p : ℝ × (ℝ × UnitAddTorus (Fin d)) => f (p.1, p.2.2))
      (μT.prod (cylinderMeasure d T)) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hw_cont : Continuous (fun p : ℝ × (ℝ × UnitAddTorus (Fin d)) => w p.2.1 p.1) :=
    hw.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
  exact (hw_cont.aestronglyMeasurable.mul hf_meas).prod_swap.integral_prod_right'

/-- Time smoothing respects almost-everywhere equality. -/
theorem timeSmooth_congr_ae {d : ℕ} {T : ℝ} (w : ℝ → ℝ → ℝ)
    {f₁ f₂ : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : f₁ =ᵐ[cylinderMeasure d T] f₂) :
    ∀ᵐ z ∂cylinderMeasure d T, timeSmooth T w f₁ z = timeSmooth T w f₂ z := by
  have hx : ∀ᵐ x ∂torusMeasure d, ∀ᵐ s ∂volume.restrict (Ioo 0 T), f₁ (s, x) = f₂ (s, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hx] with z hz
  refine integral_congr_ae ?_; filter_upwards [hz] with s hs; rw [hs]

/-- Time smoothing error is bounded by the local integral of the time derivative. -/
theorem norm_timeSmooth_canonicalRep_sub_le {d : ℕ} {T θ : ℝ} (hT : 0 < T)
    (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} {t : ℝ} (ht : t ∈ Ioo 0 T) {x : UnitAddTorus (Fin d)}
    (hgx : Integrable (fun r => g (r, x)) (volume.restrict (Ioo 0 T)))
    (hgx_iv : IntervalIntegrable (fun r => g (r, x)) volume 0 T) :
    ‖timeSmooth T (timeKernel T θ hT hθ) (canonicalRep T f g) (t, x) -
        canonicalRep T f g (t, x)‖ₑ ≤
      ∫⁻ r in Icc (t - θ * T) (t + θ * T), ‖g (r, x)‖ₑ ∂volume.restrict (Ioo 0 T) := by
  let w := timeKernel T θ hT hθ; let R := canonicalRep T f g
  have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hw_cont : Continuous (fun s => w t s) :=
    (continuous_timeKernel hT hθ).comp (continuous_const.prodMk continuous_id)
  have hw_int : Integrable (fun s => w t s) (volume.restrict (Ioo 0 T)) :=
    hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hP_int : Integrable (fun s => R (s, x)) (volume.restrict (Ioo 0 T)) := by
    refine (integrable_const (terminalTraceFun T f g x)).add ?_
    have h_cont : ContinuousOn (fun s => scalarTerminalPrimitive T g (s, x)) (Icc 0 T) := by
      have hsymm := (hgx_iv.symm).absolutelyContinuousOnInterval_intervalIntegral
        (a := T) left_mem_uIcc
      have h_eq : EqOn (fun s => ∫ r in T..s, g (r, x))
          (fun s => scalarTerminalPrimitive T g (s, x)) (uIcc 0 T) := by
        rw [uIcc_of_le hT.le]; intro s _
        exact (scalarTerminalPrimitive_eq_integral_symm T g s x).symm
      simpa [uIcc_of_le hT.le] using (hsymm.symm.congr h_eq).continuousOn
    refine Integrable.mono' (integrable_const (∫ r in Ioo 0 T, ‖g (r, x)‖))
      ((h_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact norm_scalarTerminalPrimitive_le (Ioo_subset_Icc_self hs) hgx
  have hwR_int : Integrable (fun s => w t s * R (s, x)) (volume.restrict (Ioo 0 T)) := by
    rcases (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hw_cont.continuousOn with ⟨C, hC⟩
    refine hP_int.bdd_mul (c := C) hw_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hC s (Ioo_subset_Icc_self hs)
  have hw_const_int : Integrable (fun s => w t s * R (t, x)) (volume.restrict (Ioo 0 T)) :=
    hw_int.mul_const (R (t, x))
  have hw_sub_int : Integrable (fun s => w t s * (R (s, x) - R (t, x)))
      (volume.restrict (Ioo 0 T)) :=
    (hwR_int.sub hw_const_int).congr (Eventually.of_forall fun s => by simp [Pi.sub_apply]; ring)
  have h_sub_eq : timeSmooth T w R (t, x) - R (t, x) =
      ∫ s in Ioo 0 T, w t s * (R (s, x) - R (t, x)) := by
    have h1 : ∫ s in Ioo 0 T, w t s * R (t, x) = R (t, x) := by
      rw [integral_mul_const, integral_timeKernel hT hθ hθ_le ht_Icc, one_mul]
    calc
      timeSmooth T w R (t, x) - R (t, x)
          = (∫ s in Ioo 0 T, w t s * R (s, x)) - ∫ s in Ioo 0 T, w t s * R (t, x) := by
            unfold timeSmooth; rw [h1]
      _ = ∫ s in Ioo 0 T, (w t s * R (s, x) - w t s * R (t, x)) :=
            (integral_sub hwR_int hw_const_int).symm
      _ = ∫ s in Ioo 0 T, w t s * (R (s, x) - R (t, x)) :=
            integral_congr_ae (Eventually.of_forall fun s => by ring)
  let B : ℝ := ∫ r in Icc (t - θ * T) (t + θ * T), ‖g (r, x)‖ ∂volume.restrict (Ioo 0 T)
  have h_ptwise : ∀ s ∈ Ioo 0 T, ‖w t s * (R (s, x) - R (t, x))‖ ≤ w t s * B := by
    intro s hs; by_cases hws : w t s = 0
    · simp [hws]
    · have hsupp := timeKernel_support hT hθ hθ_le ht_Icc hws
      have h_inc : R (s, x) - R (t, x) = ∫ r in t..s, g (r, x) := by
        have hs_u : s ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hs
        have ht_u : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT.le]
        have h_adj := intervalIntegral.integral_add_adjacent_intervals
          (hgx_iv.mono_set (uIcc_subset_uIcc ht_u hs_u))
          (hgx_iv.mono_set (uIcc_subset_uIcc hs_u right_mem_uIcc))
        dsimp [R, canonicalRep, scalarTerminalPrimitive]; linarith
      have h_norm_inc : ‖R (s, x) - R (t, x)‖ ≤ B := by
        rw [h_inc]; refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
        have h_sub_Ioo : uIoc t s ⊆ Ioo 0 T := fun r hr => by
          rcases mem_uIoc.mp hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
          · exact ⟨lt_of_lt_of_le ht.1 hr1.le, lt_of_le_of_lt hr2 hs.2⟩
          · exact ⟨lt_of_lt_of_le hs.1 hr1.le, lt_of_le_of_lt hr2 ht.2⟩
        have h_sub_Icc : uIoc t s ⊆ Icc (t - θ * T) (t + θ * T) := fun r hr => by
          have habs := abs_le.mp hsupp.2
          rcases mem_uIoc.mp hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [show (∫ r in uIoc t s, ‖g (r, x)‖) =
            ∫ r in uIoc t s, ‖g (r, x)‖ ∂volume.restrict (Ioo 0 T) by
          rw [Measure.restrict_restrict measurableSet_uIoc,
            inter_eq_self_of_subset_left h_sub_Ioo]]
        exact setIntegral_mono_set hgx.norm.integrableOn
          (Eventually.of_forall fun _ => norm_nonneg _) h_sub_Icc.eventuallyLE
      rw [norm_mul, Real.norm_of_nonneg (timeKernel_nonneg hT hθ t s)]
      exact mul_le_mul_of_nonneg_left h_norm_inc (timeKernel_nonneg hT hθ t s)
  have h_norm_le : ‖timeSmooth T w R (t, x) - R (t, x)‖ ≤ B := by
    rw [h_sub_eq]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hw_sub_int.norm
      (hw_int.mul_const B) measurableSet_Ioo h_ptwise).trans_eq ?_)
    rw [integral_mul_const, integral_timeKernel hT hθ hθ_le ht_Icc, one_mul]
  calc
    ‖timeSmooth T w R (t, x) - R (t, x)‖ₑ
        = ENNReal.ofReal ‖timeSmooth T w R (t, x) - R (t, x)‖ := by rw [ofReal_norm]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal h_norm_le
    _ = ∫⁻ r in Icc (t - θ * T) (t + θ * T), ‖g (r, x)‖ₑ ∂volume.restrict (Ioo 0 T) :=
          ofReal_integral_norm_eq_lintegral_enorm hgx.integrableOn

/-- A continuous multiplier preserves integrability on the finite cylinder. -/
theorem integrable_continuous_mul_cylinder {d : ℕ} {T : ℝ}
    {ψ f : ℝ × UnitAddTorus (Fin d) → ℝ} (hψ : Continuous ψ)
    (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun ζ => ψ ζ * f ζ) (cylinderMeasure d T) := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    isCompact_Icc.prod isCompact_univ
  rcases hK.exists_bound_of_continuousOn hψ.continuousOn with ⟨C, hC⟩
  refine hf.bdd_mul (c := C) hψ.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with ζ hζ
  exact hC ζ ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩

/-- Space-time smoothing using time and torus kernels. -/
noncomputable def spaceTimeSmooth {d : ℕ} (T : ℝ) (w : ℝ → ℝ → ℝ)
    (κ : UnitAddTorus (Fin d) → ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  ∫ ζ, (w z.1 ζ.1 * κ (ζ.2 - z.2)) * f ζ ∂cylinderMeasure d T

/-- Space-time smoothing of an integrable cylinder function is measurable. -/
theorem aestronglyMeasurable_spaceTimeSmooth {d : ℕ} {T : ℝ} {w : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w))
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (spaceTimeSmooth T w κ f) (cylinderMeasure d T) := by
  have hΦ : Continuous
      (fun q : (ℝ × UnitAddTorus (Fin d)) × (ℝ × UnitAddTorus (Fin d)) =>
        w q.1.1 q.2.1 * κ (q.2.2 - q.1.2)) :=
    (hw.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).mul
      (hκ.comp ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)))
  have hf_snd : AEStronglyMeasurable
      (fun q : (ℝ × UnitAddTorus (Fin d)) × (ℝ × UnitAddTorus (Fin d)) => f q.2)
      ((cylinderMeasure d T).prod (cylinderMeasure d T)) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (hΦ.aestronglyMeasurable.mul hf_snd).integral_prod_right'

/-- Space-time smoothing is spatial convolution of the time smoothing. -/
theorem spaceTimeSmooth_eq_torus_integral {d : ℕ} {T : ℝ} {w : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (z : ℝ × UnitAddTorus (Fin d)) :
    spaceTimeSmooth T w κ f z =
      ∫ y, κ y * timeSmooth T w f (z.1, z.2 + y) ∂torusMeasure d := by
  have hψ_cont : Continuous (fun ζ : ℝ × UnitAddTorus (Fin d) => w z.1 ζ.1 * κ (ζ.2 - z.2)) :=
    (hw.comp (continuous_const.prodMk continuous_fst)).mul
      (hκ.comp (continuous_snd.sub continuous_const))
  have hint := integrable_continuous_mul_cylinder hψ_cont hf
  unfold spaceTimeSmooth cylinderMeasure; rw [integral_prod_symm _ hint]
  have h_inner (x : UnitAddTorus (Fin d)) :
      (∫ s in Ioo 0 T, (w z.1 s * κ (x - z.2)) * f (s, x)) =
        κ (x - z.2) * timeSmooth T w f (z.1, x) := by
    rw [show (fun s => (w z.1 s * κ (x - z.2)) * f (s, x)) =
        fun s => κ (x - z.2) * (w z.1 s * f (s, x)) by ext s; ring, integral_const_mul]; rfl
  simp_rw [h_inner]
  rw [← integral_add_left_eq_self (fun x => κ (x - z.2) * timeSmooth T w f (z.1, x)) z.2]
  simp only [add_sub_cancel_left]

/-- The cylinder Lp norm bounds the L1 norm by the volume factor. -/
theorem integral_norm_le_of_cylinderLp {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : CylinderLp d T p) :
    ∫ ζ, ‖f ζ‖ ∂cylinderMeasure d T ≤
      ((cylinderMeasure d T univ) ^ (1 - p.toReal⁻¹)).toReal * ‖f‖ := by
  have hp : 1 ≤ p := Fact.out
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (Lp.aestronglyMeasurable f)
  simp only [ENNReal.toReal_one, div_one, one_div] at h1
  rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    ← ofReal_integral_norm_eq_lintegral_enorm ((Lp.memLp f).integrable hp)] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
    (ENNReal.rpow_ne_top_of_nonneg (one_sub_toReal_inv_nonneg p) (measure_ne_top _ _))) h1
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
    ENNReal.toReal_mul, ← Lp.norm_def, mul_comm] at h2; exact h2

/-- Smoothed bounded cylinder Sobolev families have finite Lp nets, including at infinity. -/
theorem exists_finite_net_spaceTimeSmooth {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {w : ℝ → ℝ → ℝ} (hw : Continuous (Function.uncurry w))
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    {s : Set (SobolevGraph d T p)} (hs : Bornology.IsBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set (SobolevGraph d T p), F ⊆ s ∧ F.Finite ∧ ∀ u ∈ s, ∃ v ∈ F,
      eLpNorm (fun z => spaceTimeSmooth T w κ (u.1 none) z -
        spaceTimeSmooth T w κ (v.1 none) z) p (cylinderMeasure d T) ≤ ENNReal.ofReal ε := by
  classical
  have hp : 1 ≤ p := Fact.out
  let K : Set (ℝ × UnitAddTorus (Fin d)) := Icc 0 T ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  let Φ : (ℝ × UnitAddTorus (Fin d)) × (ℝ × UnitAddTorus (Fin d)) → ℝ :=
    fun q => w q.1.1 q.2.1 * κ (q.2.2 - q.1.2)
  have hΦ : Continuous Φ :=
    (hw.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).mul
      (hκ.comp ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)))
  rcases (hK.prod hK).exists_bound_of_continuousOn hΦ.continuousOn with ⟨C₀, hC₀⟩
  let C₁ : ℝ := max C₀ 0; have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  obtain ⟨R, hR0, hR⟩ := hs.exists_pos_norm_le
  let M₁ : ℝ := ((cylinderMeasure d T univ) ^ (1 - p.toReal⁻¹)).toReal * R + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have h_L1_le (u : SobolevGraph d T p) (hu : u ∈ s) :
      ∫ ζ, ‖u.1 none ζ‖ ∂cylinderMeasure d T ≤ M₁ := by
    have hnorm : ‖u.1 none‖ ≤ R := (norm_le_pi_norm u.1 none).trans (hR u hu)
    refine (integral_norm_le_of_cylinderLp (u.1 none)).trans ?_
    have hmul : ((cylinderMeasure d T univ) ^ (1 - p.toReal⁻¹)).toReal * ‖u.1 none‖ ≤
        ((cylinderMeasure d T univ) ^ (1 - p.toReal⁻¹)).toReal * R :=
      mul_le_mul_of_nonneg_left hnorm ENNReal.toReal_nonneg
    dsimp [M₁]; linarith
  let g : SobolevGraph d T p → ℝ × UnitAddTorus (Fin d) → ℝ :=
    fun u => spaceTimeSmooth T w κ (u.1 none)
  have h_sup_bd (u : SobolevGraph d T p) (hu : u ∈ s) (z : ℝ × UnitAddTorus (Fin d)) (hz : z ∈ K) :
      |g u z| ≤ C₁ * M₁ := by
    have hf_int : Integrable (u.1 none) (cylinderMeasure d T) := (Lp.memLp (u.1 none)).integrable hp
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hf_int.norm.const_mul C₁) ?_).trans ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with ζ hζ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hC₀ (z, ζ) ⟨hz, Ioo_subset_Icc_self hζ, mem_univ _⟩).trans (le_max_left _ _))
        (norm_nonneg _)
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (h_L1_le u hu) hC₁_nn
  let Vp : ℝ := ((cylinderMeasure d T univ) ^ p.toReal⁻¹).toReal
  have hVp_nn : 0 ≤ Vp := ENNReal.toReal_nonneg
  let ε' : ℝ := ε / (Vp + 1); have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  have hη_pos : 0 < (ε' / 4) / M₁ := div_pos (by positivity) hM₁_pos
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod hK).uniformContinuousOn_of_continuous hΦ.continuousOn) ((ε' / 4) / M₁) hη_pos
  have h_equi (u : SobolevGraph d T p) (hu : u ∈ s)
      {z z' : ℝ × UnitAddTorus (Fin d)} (hz : z ∈ K) (hz' : z' ∈ K) (hdist : dist z z' < δ) :
      |g u z - g u z'| ≤ ε' / 4 := by
    have hf_int : Integrable (u.1 none) (cylinderMeasure d T) := (Lp.memLp (u.1 none)).integrable hp
    have hψz : Continuous (fun ζ : ℝ × UnitAddTorus (Fin d) => Φ (z, ζ)) :=
      hΦ.comp (continuous_const.prodMk continuous_id)
    have hψz' : Continuous (fun ζ : ℝ × UnitAddTorus (Fin d) => Φ (z', ζ)) :=
      hΦ.comp (continuous_const.prodMk continuous_id)
    have h_sub_eq : g u z - g u z' =
        ∫ ζ, (Φ (z, ζ) - Φ (z', ζ)) * u.1 none ζ ∂cylinderMeasure d T := by
      unfold g spaceTimeSmooth
      rw [← integral_sub (integrable_continuous_mul_cylinder hψz hf_int)
        (integrable_continuous_mul_cylinder hψz' hf_int)]
      exact integral_congr_ae (Eventually.of_forall fun ζ => by dsimp [Φ]; ring)
    rw [← Real.norm_eq_abs, h_sub_eq]
    refine (norm_integral_le_of_norm_le (hf_int.norm.const_mul ((ε' / 4) / M₁)) ?_).trans ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with ζ hζ
      have hζK : ζ ∈ K := ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩
      have hd : dist (z, ζ) (z', ζ) < δ := by simpa [Prod.dist_eq, hdist.le] using hdist
      have hΦ_le : ‖Φ (z, ζ) - Φ (z', ζ)‖ ≤ (ε' / 4) / M₁ := by
        rw [← dist_eq_norm]; exact (hδ_uc (z, ζ) ⟨hz, hζK⟩ (z', ζ) ⟨hz', hζK⟩ hd).le
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hΦ_le (norm_nonneg _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (h_L1_le u hu) hη_pos.le).trans_eq
        (div_mul_cancel₀ _ hM₁_pos.ne')
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨X, hX_finite, hX_cover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ : IsCompact (univ : Set ↥K)).totallyBounded δ hδ_pos
  obtain ⟨Xfin, hXfin_eq⟩ := hX_finite.exists_finset_coe
  let τ : ℝ := ε' / 4; have hτ_pos : 0 < τ := by positivity
  let bin : ℝ → ℤ := fun y => ⌊y / τ⌋
  have h_bin_close (y₁ y₂ : ℝ) (heq : bin y₁ = bin y₂) : |y₁ - y₂| ≤ τ := by
    have h1 := Int.floor_le (y₁ / τ); have h2 := Int.lt_floor_add_one (y₁ / τ)
    have h3 := Int.floor_le (y₂ / τ); have h4 := Int.lt_floor_add_one (y₂ / τ)
    have hcast : ((⌊y₁ / τ⌋ : ℤ) : ℝ) = ((⌊y₂ / τ⌋ : ℤ) : ℝ) := by exact_mod_cast heq
    have hsub : |y₁ / τ - y₂ / τ| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [show y₁ / τ - y₂ / τ = (y₁ - y₂) / τ by ring, abs_div, abs_of_pos hτ_pos,
      div_lt_iff₀ hτ_pos] at hsub; linarith
  let discr : ↥s → Xfin → ℤ := fun u v => bin (g u.1 v.1.1)
  let discrSet : Set (Xfin → ℤ) := Set.range discr
  have hPiFinite :
      (Set.pi Set.univ (fun (_ : Xfin) => Set.Icc ⌊-(C₁ * M₁) / τ⌋ ⌊(C₁ * M₁) / τ⌋)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hdiscrSet_finite : discrSet.Finite := by
    refine hPiFinite.subset ?_; rintro _ ⟨u, rfl⟩ v -
    have hbd := abs_le.mp (h_sup_bd u.1 u.2 v.1.1 v.1.2)
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hbd.1 hτ_pos.le),
      Int.floor_mono (div_le_div_of_nonneg_right hbd.2 hτ_pos.le)⟩
  choose repr h_repr_eq using fun φ (hφ : φ ∈ discrSet) => hφ
  let F : Set (SobolevGraph d T p) := (fun q : ↥discrSet => (repr q.1 q.2).1) '' Set.univ
  have hF_sub : F ⊆ s := by rintro _ ⟨q, -, rfl⟩; exact (repr q.1 q.2).2
  have hF_finite : F.Finite := by
    have : Finite ↥discrSet := hdiscrSet_finite.to_subtype
    exact (Set.toFinite Set.univ).image _
  refine ⟨F, hF_sub, hF_finite, fun u hu => ?_⟩
  let u_s : ↥s := ⟨u, hu⟩; have hu_in : discr u_s ∈ discrSet := ⟨u_s, rfl⟩
  let v_s := repr (discr u_s) hu_in
  refine ⟨v_s.1, ⟨⟨discr u_s, hu_in⟩, Set.mem_univ _, rfl⟩, ?_⟩
  have h_sup_le : ∀ z ∈ K, |g u z - g v_s.1 z| ≤ ε' := by
    intro z hz
    obtain ⟨w_pt, hw_X, hw_close⟩ := Set.mem_iUnion₂.mp (hX_cover (mem_univ ⟨z, hz⟩))
    have hw_Xfin : w_pt ∈ Xfin := by
      have : w_pt ∈ (Xfin : Set ↥K) := hXfin_eq.symm ▸ hw_X; exact this
    have h_dist : dist z w_pt.1 < δ := Metric.mem_ball.mp hw_close
    have h_mid : |g u w_pt.1 - g v_s.1 w_pt.1| ≤ ε' / 4 :=
      h_bin_close _ _ (congr_fun (h_repr_eq (discr u_s) hu_in) ⟨w_pt, hw_Xfin⟩).symm
    have h_left : |g u z - g u w_pt.1| ≤ ε' / 4 := h_equi u hu hz w_pt.2 h_dist
    have h_right : |g v_s.1 w_pt.1 - g v_s.1 z| ≤ ε' / 4 := by
      rw [abs_sub_comm]; exact h_equi v_s.1 v_s.2 hz w_pt.2 h_dist
    calc
      |g u z - g v_s.1 z|
          = |(g u z - g u w_pt.1) + (g u w_pt.1 - g v_s.1 w_pt.1) +
              (g v_s.1 w_pt.1 - g v_s.1 z)| := by ring_nf
      _ ≤ |g u z - g u w_pt.1| + |g u w_pt.1 - g v_s.1 w_pt.1| + |g v_s.1 w_pt.1 - g v_s.1 z| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ε' := by linarith
  have hdiff_meas : AEStronglyMeasurable (fun z => g u z - g v_s.1 z) (cylinderMeasure d T) :=
    (aestronglyMeasurable_spaceTimeSmooth hw hκ ((Lp.memLp (u.1 none)).integrable hp)).sub
      (aestronglyMeasurable_spaceTimeSmooth hw hκ ((Lp.memLp (v_s.1.1 none)).integrable hp))
  have h_ae : ∀ᵐ z ∂cylinderMeasure d T, ‖g u z - g v_s.1 z‖ₑ ≤ ENNReal.ofReal ε' := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with z hz
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (h_sup_le z ⟨Ioo_subset_Icc_self hz, mem_univ _⟩)
  have h_int_le : eLpNorm (fun z => g u z - g v_s.1 z) p (cylinderMeasure d T) ≤
      ENNReal.ofReal ε' * (cylinderMeasure d T univ) ^ p.toReal⁻¹ := by
    simpa only [smul_eq_mul] using eLpNorm_le_of_ae_enorm_bound hdiff_meas h_ae
  refine h_int_le.trans ?_
  have h_vol : (cylinderMeasure d T univ) ^ p.toReal⁻¹ = ENNReal.ofReal Vp :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (measure_ne_top _ _))).symm
  rw [h_vol, ← ENNReal.ofReal_mul hε'_pos.le]; refine ENNReal.ofReal_le_ofReal ?_
  rw [show ε' * Vp = ε * (Vp / (Vp + 1)) by dsimp [ε']; ring]
  have h_le_one : Vp / (Vp + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  nlinarith

end

end AnalysisBase.Sobolev
