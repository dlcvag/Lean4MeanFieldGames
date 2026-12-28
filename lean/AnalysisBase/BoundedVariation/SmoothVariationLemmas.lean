/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.FunctionalAnalysis.VectorRieszOpen

/-! # Supporting lemmas for smooth BV approximation

Normalized mollifiers, lower semicontinuity, and compactly supported smooth partitions.
These are implementation lemmas for `SmoothVariation`.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation.SmoothVariationLemmas

noncomputable section

/-! ## Global strict approximation by normalized mollifiers -/

theorem mollify_continuous_div {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) :
    Continuous (div φ.val) :=
  continuous_div_of_contDiff φ.regular

theorem mollify_div_vanishes {d : ℕ} {Ω : Set (E d)}
    (φ : UnitField d Ω) {x : E d} (hx : x ∉ tsupport φ.val) : div φ.val x = 0 :=
  div_eq_zero_of_notMem_tsupport_field hx

theorem mollify_pairing_compact {d : ℕ} {Ω : Set (E d)}
    (φ : UnitField d Ω) (f : E d → ℝ) :
    (∫ x in Ω, f x * div φ.val x) =
      ∫ x in tsupport φ.val, f x * div φ.val x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hx
    simp [mollify_div_vanishes φ hx]
  · intro x hx
    have hx' : x ∉ tsupport φ.val := fun h => hx (φ.inside h)
    simp [mollify_div_vanishes φ hx']

theorem mollify_tendsto_pairing {d : ℕ} {Ω : Set (E d)}
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, IntegrableOn (u n) Ω) (hv : LocallyIntegrableOn v Ω)
    (hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
      Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0))
    (φ : UnitField d Ω) :
    Tendsto (fun n => ∫ x in Ω, u n x * div φ.val x) atTop
      (𝓝 (∫ x in Ω, v x * div φ.val x)) := by
  simp_rw [mollify_pairing_compact φ]
  let K := tsupport φ.val
  have hK : IsCompact K := φ.compact
  have hg : Continuous (div φ.val) := mollify_continuous_div φ
  have hvK : IntegrableOn v K := hv.integrableOn_compact_subset φ.inside hK
  have huK (n : ℕ) : IntegrableOn (u n) K := (hu n).mono_set φ.inside
  have hvp : IntegrableOn (fun x => v x * div φ.val x) K :=
    hvK.mul_continuousOn hg.continuousOn hK
  have hup (n : ℕ) : IntegrableOn (fun x => u n x * div φ.val x) K :=
    (huK n).mul_continuousOn hg.continuousOn hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  apply tendsto_integral_of_L1 _ hvp.aestronglyMeasurable (Eventually.of_forall hup)
  have heq (n : ℕ) :
      (∫⁻ x in K, ‖u n x * div φ.val x - v x * div φ.val x‖ₑ) ≤
        ‖C‖ₑ * eLpNorm (u n - v) 1 (volume.restrict K) := by
    rw [eLpNorm_one_eq_lintegral_enorm ((huK n).aestronglyMeasurable.sub
      hvK.aestronglyMeasurable), ← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [← sub_mul, enorm_mul, mul_comm]
    exact mul_le_mul' (enorm_le_iff_norm_le.mpr
      ((hC x hx).trans (le_abs_self C))) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul (hconv K hK φ.inside)
      (Or.inr (by simp) : (0 : ℝ≥0∞) ≠ 0 ∨ ‖C‖ₑ ≠ ⊤)))
    (fun _ => zero_le) heq

/-- Variation is lower semicontinuous under local L¹ convergence on an open set. -/
theorem mollify_variation_lsc {d : ℕ} {Ω : Set (E d)} (_hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, MemBV Ω (u n)) (hv : LocallyIntegrableOn v Ω)
    (hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
      Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)) :
    variation Ω v ≤ Filter.liminf (fun n => variation Ω (u n)) atTop := by
  unfold variation
  apply iSup_le
  intro φ
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (mollify_tendsto_pairing (fun n => (hu n).1) hv hconv φ)
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup
    (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, u n x * div ψ.val x)) φ)

theorem mollify_compact_div {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) :
    HasCompactSupport (div φ.val) :=
  HasCompactSupport.of_support_subset_isCompact φ.compact fun _x hx =>
    by_contra fun h => hx (mollify_div_vanishes φ h)

theorem mollify_shift_div {d : ℕ} (ψ : E d → E d)
    (z x : E d) :
    div (fun w => ψ (w + z)) x = div ψ (x + z) := by
  simp only [div, coordDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : E d => (ψ y).ofLp i) (x := x) z
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) h

/-- Mollifying a function on a measurable set does not increase the variation, when `ω` stays
inside the set at distance less than the mollifier radius. -/
theorem mollify_variation_le_ball {d : ℕ} {Ω Ω' ω : Set (E d)}
    (hΩ' : MeasurableSet Ω') (hΩ'sub : Ω' ⊆ Ω)
    {f : E d → ℝ} (hf : IntegrableOn f Ω' volume) (φ : ContDiffBump (0 : E d))
    (hsub : ∀ x ∈ ω, ∀ z ∈ ball (0 : E d) φ.rOut, x - z ∈ Ω') :
    variation ω ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ω'.indicator f)) ≤
      variation Ω f := by
  rcases eq_or_ne (variation Ω f) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  refine iSup_le fun ψ => ?_
  let η : E d → ℝ := φ.normed volume
  let f₀ : E d → ℝ := Ω'.indicator f
  let u : E d → ℝ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀
  have hf₀ : Integrable f₀ volume := integrable_indicator_iff hΩ' |>.mpr hf
  have hη_cont : Continuous η := φ.continuous_normed
  have hη_cpt : HasCompactSupport η := φ.hasCompactSupport_normed
  have hdiv_cont : Continuous (div ψ.val) := mollify_continuous_div ψ
  have hdiv_cpt : HasCompactSupport (div ψ.val) := mollify_compact_div ψ
  obtain ⟨M, hM⟩ := hdiv_cpt.exists_bound_of_continuous hdiv_cont
  have hprod_int : Integrable (fun p : E d × E d => η p.2 * f₀ (p.1 - p.2) * div ψ.val p.1)
      (volume.prod volume) := by
    have h1 : Integrable (fun p : E d × E d => η p.1 * f₀ (p.2 - p.1)) (volume.prod volume) := by
      have hswap : Integrable (fun p : E d × E d => η p.1 * f₀ p.2) (volume.prod volume) :=
        φ.integrable_normed.mul_prod hf₀
      have hmp : MeasurePreserving (fun p : E d × E d => (p.1, p.2 - p.1))
          (volume.prod volume) (volume.prod volume) :=
        MeasureTheory.measurePreserving_prod_sub volume volume
      exact (hmp.integrable_comp_of_integrable hswap).congr
        (Eventually.of_forall fun p => rfl)
    have h2 : Integrable (fun p : E d × E d => η p.1 * f₀ (p.2 - p.1) * div ψ.val p.2)
        (volume.prod volume) :=
      (h1.bdd_mul (hdiv_cont.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun p => hM p.2)).congr (Eventually.of_forall fun p => by
          dsimp
          ring)
    exact h2.swap
  have h_omega_eq : (∫ x in ω, u x * div ψ.val x) = ∫ x, u x * div ψ.val x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hnot : x ∉ tsupport ψ.val := fun h => hx (ψ.inside h)
    simp [mollify_div_vanishes ψ hnot]
  have h_fubini : (∫ x, u x * div ψ.val x) =
      ∫ z, η z * (∫ x, f₀ (x - z) * div ψ.val x) := by
    calc ∫ x, u x * div ψ.val x
        = ∫ x, (∫ z, η z * f₀ (x - z) * div ψ.val x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [u, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
            ← integral_mul_const]
      _ = ∫ z, (∫ x, η z * f₀ (x - z) * div ψ.val x) := integral_integral_swap hprod_int
      _ = ∫ z, η z * (∫ x, f₀ (x - z) * div ψ.val x) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [mul_assoc, integral_const_mul]
  have h_inner_le : ∀ z : E d,
      η z * (∫ x, f₀ (x - z) * div ψ.val x) ≤ η z * (variation Ω f).toReal := by
    intro z
    by_cases hz : z ∈ ball (0 : E d) φ.rOut
    · refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed z)
      let ψ_z_val : E d → E d := fun w => ψ.val (w + z)
      have hψ_z_reg : ContDiff ℝ 1 ψ_z_val :=
        ψ.regular.comp (contDiff_id.add contDiff_const)
      have hψ_z_cpt : HasCompactSupport ψ_z_val :=
        ψ.compact.comp_homeomorph (Homeomorph.addRight z)
      have hψ_z_in_Ω' : tsupport ψ_z_val ⊆ Ω' := by
        intro w hw
        have hw' : w ∈ tsupport (ψ.val ∘ Homeomorph.addRight z) := hw
        rw [tsupport_comp_eq_preimage ψ.val (Homeomorph.addRight z)] at hw'
        simpa using hsub (w + z) (ψ.inside hw') z hz
      have hψ_z_in : tsupport ψ_z_val ⊆ Ω := hψ_z_in_Ω'.trans hΩ'sub
      have hψ_z_bnd : ∀ w, ‖ψ_z_val w‖ ≤ 1 := fun w => ψ.bound (w + z)
      let ψ_z : UnitField d Ω := ⟨ψ_z_val, hψ_z_reg, hψ_z_cpt, hψ_z_in, hψ_z_bnd⟩
      have h_shift : (∫ x, f₀ (x - z) * div ψ.val x) = ∫ w in Ω, f w * div ψ_z.val w := by
        calc ∫ x, f₀ (x - z) * div ψ.val x
            = ∫ w, f₀ w * div ψ.val (w + z) := by
              have hsub_eq := integral_sub_right_eq_self (μ := (volume : Measure (E d)))
                (fun w => f₀ w * div ψ.val (w + z)) z
              refine Eq.trans ?_ hsub_eq
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp
              rw [sub_add_cancel]
          _ = ∫ w, f₀ w * div ψ_z.val w := by
              refine integral_congr_ae (Eventually.of_forall fun w => ?_)
              dsimp [ψ_z]
              rw [mollify_shift_div ψ.val z w]
          _ = ∫ w in Ω, f w * div ψ_z.val w := by
              rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
              · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
                by_cases hw : w ∈ tsupport ψ_z.val
                · simp [f₀, Set.indicator_of_mem (hψ_z_in_Ω' hw)]
                · simp [mollify_div_vanishes ψ_z hw]
              · intro w hw
                have hnot : w ∉ tsupport ψ_z.val := fun h => hw (ψ_z.inside h)
                simp [mollify_div_vanishes ψ_z hnot]
      rw [h_shift]
      have hle : ENNReal.ofReal (∫ w in Ω, f w * div ψ_z.val w) ≤ variation Ω f :=
        le_iSup (fun χ : UnitField d Ω => ENNReal.ofReal (∫ w in Ω, f w * div χ.val w)) ψ_z
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
    · have hη0 : η z = 0 := by
        by_contra hne
        have hmem : z ∈ Function.support η := Function.mem_support.mpr hne
        rw [φ.support_normed_eq] at hmem
        exact hz hmem
      simp [hη0]
  have h_int_lhs : Integrable (fun z => η z * (∫ x, f₀ (x - z) * div ψ.val x)) volume := by
    simpa [mul_assoc, integral_const_mul] using hprod_int.integral_prod_right
  have h_tot : (∫ x in ω, u x * div ψ.val x) ≤ (variation Ω f).toReal := by
    rw [h_omega_eq, h_fubini]
    calc ∫ z, η z * (∫ x, f₀ (x - z) * div ψ.val x)
        ≤ ∫ z, η z * (variation Ω f).toReal :=
          integral_mono h_int_lhs (φ.integrable_normed.mul_const _) h_inner_le
      _ = (∫ z, η z) * (variation Ω f).toReal := integral_mul_const _ _
      _ = (variation Ω f).toReal := by rw [φ.integral_normed, one_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr h_tot

/-- The closed-ball form of `mollify_variation_le_ball`. -/
theorem mollify_variation_le {d : ℕ} {Ω Ω' ω : Set (E d)}
    (hΩ' : MeasurableSet Ω') (hΩ'sub : Ω' ⊆ Ω)
    {f : E d → ℝ} (hf : IntegrableOn f Ω' volume) (φ : ContDiffBump (0 : E d))
    (hsub : ∀ x ∈ ω, ∀ z ∈ closedBall (0 : E d) φ.rOut, x - z ∈ Ω') :
    variation ω ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ω'.indicator f)) ≤
      variation Ω f :=
  mollify_variation_le_ball hΩ' hΩ'sub hf φ fun x hx z hz =>
    hsub x hx z (ball_subset_closedBall hz)

theorem mollify_small_l1 {d : ℕ}
    {w : E d → ℝ} (hw : Integrable w volume) {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ η : ContDiffBump (0 : E d), η.rOut < r₀ ∧
      (∫⁻ x : E d,
        ‖((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x‖ₑ) ≤
        ENNReal.ofReal ε := by
  have hw_mem : MemLp w 1 volume := memLp_one_iff_integrable.mpr hw
  let subMap : C(E d, C(E d, E d)) :=
    (ContinuousMap.mk (fun p : E d × E d => p.2 - p.1)
      (continuous_snd.sub continuous_fst)).curry
  let shiftLp : E d → Lp ℝ 1 (volume : Measure (E d)) := fun y =>
    Lp.compMeasurePreserving (subMap y) (measurePreserving_sub_right volume y) (hw_mem.toLp w)
  have h_cont : Continuous shiftLp :=
    continuous_const.compMeasurePreservingLp subMap.continuous
      (fun y => measurePreserving_sub_right volume y) ENNReal.one_ne_top
  have h_zero : shiftLp 0 = hw_mem.toLp w := by
    ext1
    refine (Lp.coeFn_compMeasurePreserving (hw_mem.toLp w)
      (measurePreserving_sub_right volume 0)).trans ?_
    filter_upwards with x
    change (hw_mem.toLp w) (x - 0) = (hw_mem.toLp w) x
    rw [sub_zero]
  have h_nhds : {y : E d | dist (shiftLp y) (hw_mem.toLp w) < ε} ∈ 𝓝 (0 : E d) := by
    have ht := h_cont.tendsto 0
    rw [h_zero] at ht
    exact ht (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  set R : ℝ := min r₀ δ / 2
  have hR_pos : 0 < R := by positivity
  let η : ContDiffBump (0 : E d) :=
    { rIn := R / 2
      rOut := R
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨η, by dsimp [η, R]; linarith [min_le_left r₀ δ], ?_⟩
  set w' : E d → ℝ := hw.aestronglyMeasurable.mk w
  have hw'_meas : Measurable w' := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw'_ae : w =ᵐ[volume] w' := hw.aestronglyMeasurable.ae_eq_mk
  have hw'_int : Integrable w' volume := hw.congr hw'_ae
  set φN : E d → ℝ := η.normed volume
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  have hptwise (x : E d) :
      ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x‖ₑ ≤
        ∫⁻ y : E d, ENNReal.ofReal (φN y) * ‖w' (x - y) - w' x‖ₑ := by
    have hint1 : Integrable (fun y => φN y * w' (x - y)) volume :=
      hφN_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφN_cont
        hw'_int.locallyIntegrable x
    have hint2 : Integrable (fun y => φN y * w' x) volume :=
      η.integrable_normed.mul_const _
    have hsub : ((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x =
        ∫ y : E d, φN y * (w' (x - y) - w' x) := by
      have hRHS : (∫ y : E d, φN y * (w' (x - y) - w' x)) =
          (∫ y : E d, φN y * w' (x - y)) - ∫ y : E d, φN y * w' x := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
      have hconst : (∫ y : E d, φN y * w' x) = w' x := by
        rw [integral_mul_const, show φN = η.normed volume from rfl, η.integral_normed, one_mul]
      rw [hRHS, convolution_lsmul, hconst]
      rfl
    rw [hsub]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal (η.nonneg_normed y)]
  have hg_meas : Measurable
      (fun p : E d × E d => ENNReal.ofReal (φN p.2) * ‖w' (p.1 - p.2) - w' p.1‖ₑ) :=
    ((ENNReal.measurable_ofReal.comp hφN_cont.measurable).comp measurable_snd).mul
      (((hw'_meas.comp (measurable_fst.sub measurable_snd)).sub
        (hw'_meas.comp measurable_fst)).enorm)
  have h_bd_y (y : E d) :
      ENNReal.ofReal (φN y) * (∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ) ≤
        ENNReal.ofReal (φN y) * ENNReal.ofReal ε := by
    by_cases hy : y ∈ Metric.ball (0 : E d) η.rOut
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hy_δ : y ∈ Metric.ball (0 : E d) δ := by
        rw [Metric.mem_ball, dist_zero_right] at hy ⊢
        have : η.rOut < δ := by dsimp [η, R]; linarith [min_le_right r₀ δ]
        exact hy.trans this
      have h_dist : dist (shiftLp y) (hw_mem.toLp w) < ε := hδ_sub hy_δ
      have h_ae_diff :
          ⇑(shiftLp y - hw_mem.toLp w) =ᵐ[volume] fun x => w' (x - y) - w' x := by
        have h_sh : ⇑(shiftLp y) =ᵐ[volume] fun x => w' (x - y) :=
          (Lp.coeFn_compMeasurePreserving (hw_mem.toLp w)
            (measurePreserving_sub_right volume y)).trans
            ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
              (hw_mem.coeFn_toLp.trans hw'_ae))
        filter_upwards [Lp.coeFn_sub (shiftLp y) (hw_mem.toLp w), h_sh,
          hw_mem.coeFn_toLp.trans hw'_ae] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      have h_eq_l : (∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ) =
          eLpNorm ⇑(shiftLp y - hw_mem.toLp w) 1 volume := by
        have h_eq1 : (∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ) =
            eLpNorm (fun x => w' (x - y) - w' x) 1 volume :=
          (eLpNorm_one_eq_lintegral_enorm
            ((hw'_meas.comp (measurable_id.sub_const y)).sub hw'_meas).aestronglyMeasurable).symm
        rw [h_eq1, eLpNorm_congr_ae h_ae_diff.symm]
      rw [h_eq_l, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def, ← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal h_dist.le
    · have hφN_zero : φN y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support φN := hne
        rw [η.support_normed_eq] at hmem
        exact hy hmem
      simp [hφN_zero]
  have hconv_eq :
      (φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) =
        (φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') :=
    convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (ae_eq_refl φN) hw'_ae
  have h_ae_lhs :
      (fun x : E d => ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x) - w x‖ₑ) =ᵐ[volume]
        (fun x : E d => ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x‖ₑ) := by
    filter_upwards [hw'_ae] with x hx
    rw [hconv_eq, hx]
  have hint_one : (∫⁻ y : E d, ENNReal.ofReal (φN y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal η.integrable_normed
      (Eventually.of_forall η.nonneg_normed), η.integral_normed, ENNReal.ofReal_one]
  rw [lintegral_congr_ae h_ae_lhs]
  calc (∫⁻ x : E d, ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x‖ₑ)
      ≤ ∫⁻ x : E d, ∫⁻ y : E d, ENNReal.ofReal (φN y) * ‖w' (x - y) - w' x‖ₑ :=
        lintegral_mono hptwise
    _ = ∫⁻ y : E d, ∫⁻ x : E d, ENNReal.ofReal (φN y) * ‖w' (x - y) - w' x‖ₑ := by
        rw [lintegral_lintegral_swap hg_meas.aemeasurable]
    _ = ∫⁻ y : E d, ENNReal.ofReal (φN y) * ∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ := by
        refine lintegral_congr fun y => lintegral_const_mul _ ?_
        exact ((hw'_meas.comp (measurable_id.sub_const y)).sub hw'_meas).enorm
    _ ≤ ∫⁻ y : E d, ENNReal.ofReal (φN y) * ENNReal.ofReal ε :=
        lintegral_mono h_bd_y
    _ = (∫⁻ y : E d, ENNReal.ofReal (φN y)) * ENNReal.ofReal ε :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hφN_cont.measurable)
    _ = ENNReal.ofReal ε := by rw [hint_one, one_mul]


/-! ## Compactly supported partitions on an arbitrary open domain -/

theorem smooth_compact_cutoff_infty {d : ℕ} {K U : Set (E d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E d → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) :=
  FunctionalAnalysis.exists_contDiff_cutoff hK hU hKU

/-- Smooth compactly supported weights with locally finite sum one on the open domain.
The finite partial sums are bounded by one everywhere in the ambient space. -/
theorem smooth_open_partition {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    ∃ ζ : ℕ → E d → ℝ,
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (ζ i) ∧
        HasCompactSupport (ζ i) ∧ tsupport (ζ i) ⊆ Ω ∧ ∀ x, 0 ≤ ζ i x) ∧
      (∀ N x, (∑ i ∈ Finset.range N, ζ i x) ≤ 1) ∧
      ∀ x ∈ Ω, ∃ N, ∀ᶠ y in 𝓝 x,
        (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1 := by
  classical
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  let A (n : ℕ) : Set (E d) := Subtype.val '' K n
  have hAc (n : ℕ) : IsCompact (A n) := (K.isCompact n).image continuous_subtype_val
  have hAs (n : ℕ) : A n ⊆ Ω := by rintro _ ⟨x, _, rfl⟩; exact x.property
  choose χ hχs hχc hχin hχb hχone using
    fun n => smooth_compact_cutoff_infty (hAc n) hΩ (hAs n)
  let ζ (n : ℕ) (x : E d) := χ n x * ∏ j ∈ Finset.range n, (1 - χ j x)
  have hsum (N : ℕ) (x : E d) :
      (∑ i ∈ Finset.range N, ζ i x) =
        1 - ∏ i ∈ Finset.range N, (1 - χ i x) := by
    induction N with
    | zero => simp [ζ]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]
      dsimp [ζ]
      ring
  refine ⟨ζ, fun n => ⟨?_, (hχc n).mul_right,
    tsupport_mul_subset_left.trans (hχin n), ?_⟩, ?_, ?_⟩
  · exact (hχs n).mul (contDiff_prod fun j _ => contDiff_const.sub (hχs j))
  · intro x
    exact mul_nonneg (hχb n x).1
      (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hχb j x).2)
  · intro N x
    rw [hsum]
    exact sub_le_self _ (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hχb j x).2)
  · intro x hx
    obtain ⟨n, hn⟩ := K.exists_mem_nhds ⟨x, hx⟩
    have hAn : A n ∈ 𝓝 x := hΩ.isOpenMap_subtype_val.image_mem_nhds hn
    refine ⟨n + 1, ?_⟩
    filter_upwards [hAn] with y hy
    have hχny : χ n y = 1 := hχone n y hy
    have hp (i : ℕ) (hi : n < i) : (∏ j ∈ Finset.range i, (1 - χ j y)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by rw [hχny, sub_self])
    constructor
    · intro i hi
      dsimp [ζ]
      rw [hp i (by omega), mul_zero]
    · rw [hsum, hp (n + 1) (Nat.lt_succ_self n), sub_zero]

/-- A single small mollifier controls an L¹ error and a uniform error simultaneously. -/
theorem mollify_l1_and_uniform {d : ℕ} {u ζ : E d → ℝ}
    (hu : Integrable u volume) (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    {r ε δ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ContDiffBump (0 : E d), η.rOut < r ∧
      (∫⁻ x, ‖((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ)
        ≤ ENNReal.ofReal ε ∧
      ∀ x, dist (((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) x)
        (ζ x) ≤ δ := by
  obtain ⟨s, hs, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hζc.uniformContinuous_of_continuous hζ) δ hδ
  obtain ⟨η, hηr, hηerr⟩ := mollify_small_l1 hu (lt_min hr hs) hε
  refine ⟨η, hηr.trans_le (min_le_left _ _), hηerr, fun x => ?_⟩
  exact η.dist_normed_convolution_le hζ.aestronglyMeasurable fun y hy =>
    (hclose ((mem_ball.mp hy).trans (hηr.trans_le (min_le_right _ _)))).le

theorem mollify_div_mul {d : ℕ} {ζ : E d → ℝ} {ψ : E d → E d}
    (hζ : ContDiff ℝ 1 ζ) (hψ : ContDiff ℝ 1 ψ) (x : E d) :
    div (fun y => ζ y • ψ y) x = ζ x * div ψ x + fderiv ℝ ζ x (ψ x) := by
  have hp (i : Fin d) : DifferentiableAt ℝ (fun y => ψ y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hψ).differentiable (by simp) x
  have hsum : (∑ i, coordDeriv ζ i x * ψ x i) = fderiv ℝ ζ x (ψ x) := by
    have h := congrArg (fderiv ℝ ζ x)
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (ψ x))
    simpa [map_sum, map_smul, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, coordDeriv, mul_comm] using h
  change (∑ i, fderiv ℝ (fun y => ζ y * ψ y i) x
    (EuclideanSpace.single i 1)) = _
  simp_rw [fderiv_fun_mul (hζ.differentiable (by simp) x) (hp _)]
  simp only [add_apply, smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hsum]
  unfold div coordDeriv
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem mollify_div_convolution {d : ℕ} {ψ : E d → E d}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (η : ContDiffBump (0 : E d)) (x : E d) :
    div (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x =
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] div ψ) x := by
  classical
  let L : ℝ →L[ℝ] E d →L[ℝ] E d := ContinuousLinearMap.lsmul ℝ ℝ
  let : CompleteSpace (E d →L[ℝ] E d) := FiniteDimensional.complete ℝ _
  let T : (E d →L[ℝ] E d) →L[ℝ] ℝ := ∑ i : Fin d,
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.single i 1))
  have hT {f : E d → E d} (hf : Differentiable ℝ f) (y : E d) :
      div f y = T (fderiv ℝ f y) := by
    simp only [div, coordDeriv, T, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
      (hf y).hasFDerivAt
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f) y
      (EuclideanSpace.single i 1) = _
    rw [hi.fderiv]
    rfl
  have hder (y : E d) := hψc.hasFDerivAt_convolution_right (μ := volume) L
    η.integrable_normed.locallyIntegrable hψ y
  have hint := (hψc.fderiv ℝ).convolutionExists_right (μ := volume) (L.precompR (E d))
    η.integrable_normed.locallyIntegrable (hψ.continuous_fderiv (by simp)) x
  have hscale (a : ℝ) (A : E d →L[ℝ] E d) :
      (L.precompR (E d)) a A = a • A := by
    ext z
    rfl
  rw [hT (fun y => (hder y).differentiableAt) x, (hder x).fderiv,
    convolution_def, ← T.integral_comp_comm hint, convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  rw [hscale, map_smul, smul_eq_mul, ← hT (hψ.differentiable (by simp))]
  rfl

theorem mollify_adjoint {d : ℕ} {u f : E d → ℝ}
    (hu : Integrable u volume) (hf : Continuous f) (hfc : HasCompactSupport f)
    (η : ContDiffBump (0 : E d)) :
    (∫ x, (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x * f x) =
      ∫ x, u x * (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  let a := η.normed volume
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hb : Integrable (fun p : E d × E d => a p.1 * u p.2)
      (volume.prod volume) := η.integrable_normed.mul_prod hu
  have hs : Integrable (fun p : E d × E d => a p.1 * u (p.2 - p.1))
      (volume.prod volume) :=
    ((measurePreserving_prod_sub volume volume).integrable_comp_of_integrable hb).congr
      (Eventually.of_forall fun _ => rfl)
  have hP : Integrable (fun p : E d × E d => a p.1 * u (p.2 - p.1) * f p.2)
      (volume.prod volume) :=
    (hs.bdd_mul (hf.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => hM p.2)).congr
      (Eventually.of_forall fun p => by dsimp; ring)
  have hQ : Integrable (fun p : E d × E d => a p.1 * u p.2 * f (p.2 + p.1))
      (volume.prod volume) :=
    (hb.bdd_mul (hf.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => hM (p.2 + p.1))).congr
      (Eventually.of_forall fun p => by dsimp; ring)
  have heven (w : E d) : (∫ z, a z * f (w + z)) =
      (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) w := by
    simpa only [a, η.normed_neg, sub_neg_eq_add, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (integral_neg_eq_self (fun z => η.normed volume z * f (w - z)) volume)
  change (∫ x, (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x * f x) = _
  calc
    (∫ x, (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x * f x)
        = ∫ x, ∫ z, a z * u (x - z) * f x := by
          apply integral_congr_ae
          filter_upwards with x
          simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
            ← integral_mul_const]
    _ = ∫ z, ∫ x, a z * u (x - z) * f x := integral_integral_swap hP.swap
    _ = ∫ z, ∫ w, a z * u w * f (w + z) := by
          apply integral_congr_ae
          filter_upwards with z
          simpa only [sub_add_cancel] using
            (integral_sub_right_eq_self (μ := (volume : Measure (E d)))
              (fun w => a z * u w * f (w + z)) z)
    _ = ∫ w, ∫ z, a z * u w * f (w + z) := integral_integral_swap hQ
    _ = ∫ w, u w * (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) w := by
          apply integral_congr_ae
          filter_upwards with w
          rw [← heven w, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with z
          ring

/-- Local finite-range identities can be made uniform near a compact test support. -/
theorem partition_compact_range {d : ℕ} {Ω K : Set (E d)}
    {ζ : ℕ → E d → ℝ} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hloc : ∀ x ∈ Ω, ∃ N, ∀ᶠ y in 𝓝 x,
      (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1) :
    ∃ N, ∀ᶠ y in 𝓝ˢ K,
      (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1 := by
  let P (N : ℕ) (y : E d) :=
    (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1
  have hmono {m n : ℕ} (hmn : m ≤ n) {y : E d} (hy : P m y) : P n y := by
    refine ⟨fun i hi => hy.1 i (hmn.trans hi), ?_⟩
    calc (∑ i ∈ Finset.range n, ζ i y)
        = ∑ i ∈ Finset.range m, ζ i y := by
            symm
            apply Finset.sum_subset (Finset.range_mono hmn)
            intro i _ hi
            exact hy.1 i (Nat.le_of_not_gt (by simpa using hi))
      _ = 1 := hy.2
  let U (N : ℕ) : Set (E d) := {x | ∀ᶠ y in 𝓝 x, P N y}
  have hUopen (N : ℕ) : IsOpen (U N) := isOpen_setOfPred_eventually_nhds
  have hUmono : Monotone U := by
    intro m n hmn x hx
    exact hx.mono fun y hy => hmono hmn hy
  have hcover : K ⊆ ⋃ N, U N := by
    intro x hx
    obtain ⟨N, hN⟩ := hloc x (hKΩ hx)
    exact mem_iUnion.mpr ⟨N, hN⟩
  obtain ⟨N, hN⟩ := hK.elim_directed_cover U hUopen hcover hUmono.directed_le
  exact ⟨N, eventually_nhdsSet_iff_forall.mpr (fun x hx => hN hx)⟩

theorem partition_smooth_sum {d : ℕ} {Ω : Set (E d)}
    {ζ w : ℕ → E d → ℝ}
    (hζ : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (ζ i))
    (hw : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (w i))
    (hloc : ∀ x ∈ Ω, ∃ N, ∀ᶠ y in 𝓝 x, ∀ i, N ≤ i → ζ i y = 0) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => ∑ᶠ i, ζ i x * w i x) Ω := by
  intro x hx
  obtain ⟨N, hN⟩ := hloc x hx
  have heq : (fun y => ∑ᶠ i, ζ i y * w i y) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ Finset.range N, ζ i y * w i y) := by
    filter_upwards [hN] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hn
    have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
    exact hi (by simp [hy i hiN])
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => ∑ i ∈ Finset.range N, ζ i y * w i y) :=
    ContDiff.sum fun i _ => (hζ i).mul (hw i)
  exact (hs.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Averaging a weighted unit field is bounded by the averaged scalar weight. -/
theorem mollify_weighted_field_bound {d : ℕ} {ζ : E d → ℝ}
    (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) (hζnonneg : ∀ x, 0 ≤ ζ x)
    {ψ : E d → E d} (hψcont : Continuous ψ) (hψ : ∀ x, ‖ψ x‖ ≤ 1)
    (η : ContDiffBump (0 : E d)) (x : E d) :
    ‖(η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun y => ζ y • ψ y)) x‖ ≤
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) x := by
  have hint := hζc.smul_right.convolutionExists_right (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) η.integrable_normed.locallyIntegrable (hζ.smul hψcont) x
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm
    (hζc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      η.integrable_normed.locallyIntegrable hζ x) ?_)
  filter_upwards with y
  simp only [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (η.nonneg_normed y), abs_of_nonneg (hζnonneg (x - y)), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hψ (x - y)) (hζnonneg (x - y))).trans_eq (mul_one _))
    (η.nonneg_normed y)

/-- The finite averaged test field has norm at most one plus the uniform smoothing errors. -/
theorem mollify_partition_field_bound {d N : ℕ} {ζ : ℕ → E d → ℝ}
    (hζ : ∀ i, Continuous (ζ i)) (hζc : ∀ i, HasCompactSupport (ζ i))
    (hζnonneg : ∀ i x, 0 ≤ ζ i x)
    (hsum : ∀ x, (∑ i ∈ Finset.range N, ζ i x) ≤ 1)
    {ψ : E d → E d} (hψcont : Continuous ψ) (hψ : ∀ x, ‖ψ x‖ ≤ 1)
    (η : ℕ → ContDiffBump (0 : E d)) {δ : ℕ → ℝ}
    (herr : ∀ i x, dist
      (((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ i) x)
      (ζ i x) ≤ δ i) (x : E d) :
    ‖∑ i ∈ Finset.range N, ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun y => ζ i y • ψ y)) x‖ ≤ 1 + ∑ i ∈ Finset.range N, δ i := by
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i ∈ Finset.range N, ‖((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun y => ζ i y • ψ y)) x‖) ≤ ∑ i ∈ Finset.range N, (ζ i x + δ i) := by
        apply Finset.sum_le_sum
        intro i _
        refine (mollify_weighted_field_bound (hζ i) (hζc i) (hζnonneg i)
          hψcont hψ (η i) x).trans ?_
        have hi := (abs_le.mp (show |((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] ζ i) x - ζ i x| ≤ δ i by simpa only [Real.dist_eq] using herr i x)).2
        linarith
    _ ≤ 1 + ∑ i ∈ Finset.range N, δ i := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hsum x) le_rfl

/-- A radius depending only on the cutoff keeps every averaged weighted field inside the domain. -/
theorem mollify_weighted_field_support_radius {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {ζ : E d → ℝ} (hζc : HasCompactSupport ζ)
    (hζΩ : tsupport ζ ⊆ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ContDiffBump (0 : E d), η.rOut < r →
      ∀ ψ : E d → E d,
        tsupport (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y => ζ y • ψ y)) ⊆ Ω := by
  obtain ⟨r, hr, hrΩ⟩ := hζc.isCompact.exists_cthickening_subset_open hΩ hζΩ
  refine ⟨r, hr, fun η hη ψ => ?_⟩
  refine Subset.trans (b := cthickening r (tsupport ζ)) ?_ hrΩ
  apply closure_minimal ?_ isClosed_cthickening
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    Set.mem_add.mp (support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ) hx)
  have hyζ : y ∈ tsupport ζ :=
    tsupport_smul_subset_left ζ ψ (subset_tsupport _ hy)
  have hzη : z ∈ closedBall (0 : E d) η.rOut := by
    rw [← η.tsupport_normed_eq (μ := volume)]
    exact subset_tsupport _ hz
  apply mem_cthickening_of_dist_le (y + z) y r (tsupport ζ) hyζ
  simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using
    (mem_closedBall.mp hzη).trans hη.le

/-- Differentiating the finite partition identity cancels the cutoff derivatives on a test field. -/
theorem partition_derivative_cancellation {d N : ℕ} {ζ : ℕ → E d → ℝ}
    (hζ : ∀ i, ContDiff ℝ 1 (ζ i)) {ψ : E d → E d}
    (hN : ∀ᶠ y in 𝓝ˢ (tsupport ψ), (∑ i ∈ Finset.range N, ζ i y) = 1)
    (x : E d) :
    (∑ i ∈ Finset.range N, fderiv ℝ (ζ i) x (ψ x)) = 0 := by
  classical
  by_cases hx : x ∈ tsupport ψ
  · have hs : (fun y => ∑ i ∈ Finset.range N, ζ i y) =ᶠ[𝓝 x]
        (fun _ => (1 : ℝ)) := eventually_nhdsSet_iff_forall.mp hN x hx
    have hz : fderiv ℝ (fun y => ∑ i ∈ Finset.range N, ζ i y) x = 0 := by
      simpa using hs.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (fun i _ => (hζ i).differentiable (by simp) x)] at hz
    simpa only [sum_apply, zero_apply] using
      congrArg (fun A : E d →L[ℝ] ℝ => A (ψ x)) hz
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- A finite sum of averaged weighted tests is a compactly supported C¹ field in the domain. -/
theorem mollify_partition_field_regular {d N : ℕ} {Ω : Set (E d)}
    {ζ : ℕ → E d → ℝ} (hζ : ∀ i, ContDiff ℝ 1 (ζ i))
    (hζc : ∀ i, HasCompactSupport (ζ i)) (φ : UnitField d Ω)
    (η : ℕ → ContDiffBump (0 : E d))
    (hinside : ∀ i, tsupport ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] (fun y => ζ i y • φ.val y)) ⊆ Ω) :
    let Ψ := fun x => ∑ i ∈ Finset.range N,
      ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => ζ i y • φ.val y)) x
    ContDiff ℝ 1 Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ Ω := by
  classical
  let F (i : ℕ) := (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun y => ζ i y • φ.val y)
  have hFr (i : ℕ) : ContDiff ℝ 1 (F i) :=
    (hζc i).smul_right.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (η i).integrable_normed.locallyIntegrable ((hζ i).smul φ.regular)
  have hFc (i : ℕ) : HasCompactSupport (F i) :=
    (η i).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (hζc i).smul_right
  have hFs (n : ℕ) : tsupport (fun x => ∑ i ∈ Finset.range n, F i x) ⊆ Ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (tsupport_add _ _).trans (union_subset ih (hinside n))
  refine ⟨ContDiff.sum (fun i _ => hFr i), ?_, hFs N⟩
  convert (HasCompactSupport.finset_sum (s := Finset.range N) (fun i _ => hFc i)) using 1
  ext x
  simp only [Finset.sum_apply, F]

/-- Choose mollifiers with summable errors small against each cutoff's derivative bound. -/
theorem mollify_partition_choice {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : Integrable u volume) {ζ : ℕ → E d → ℝ}
    (hζ : ∀ i, ContDiff ℝ 1 (ζ i)) (hζc : ∀ i, HasCompactSupport (ζ i))
    (hζΩ : ∀ i, tsupport (ζ i) ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℕ → ContDiffBump (0 : E d)) (q M : ℕ → ℝ),
      (∀ i, 0 < q i) ∧ HasSum q ε ∧
      (∑' i, ENNReal.ofReal (q i)) = ENNReal.ofReal ε ∧
      (∀ i, 0 ≤ M i ∧ ∀ x, ‖fderiv ℝ (ζ i) x‖ ≤ M i) ∧
      (∀ i (ψ : E d → E d),
        tsupport ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y => ζ i y • ψ y)) ⊆ Ω) ∧
      (∀ i x, dist
        (((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ i) x)
        (ζ i x) ≤ q i) ∧
      ∀ i, (∫⁻ x, ‖((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] u) x - u x‖ₑ) ≤ ENNReal.ofReal (q i / (M i + 1)) ∧
        (∫⁻ x, ‖((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] u) x - u x‖ₑ) ≤ ENNReal.ofReal (q i) := by
  choose M hM using fun i => ((hζc i).fderiv ℝ).exists_bound_of_continuous
    ((hζ i).continuous_fderiv (by simp))
  have hMnonneg (i : ℕ) : 0 ≤ M i := (norm_nonneg _).trans (hM i 0)
  have hden (i : ℕ) : 0 < M i + 1 := by linarith [hMnonneg i]
  let q (i : ℕ) : ℝ := ε / 2 / 2 ^ i
  have hq (i : ℕ) : 0 < q i := by dsimp [q]; positivity
  have hqsum : HasSum q ε := hasSum_geometric_two' ε
  have hqsumE : (∑' i, ENNReal.ofReal (q i)) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hq i).le) hqsum.summable,
      hqsum.tsum_eq]
  choose r hr hs using fun i =>
    mollify_weighted_field_support_radius hΩ (hζc i) (hζΩ i)
  choose η hηr hηL hηuniform using fun i =>
    mollify_l1_and_uniform hu (hζ i).continuous (hζc i) (hr i)
      (div_pos (hq i) (hden i)) (hq i)
  refine ⟨η, q, M, hq, hqsum, hqsumE, fun i => ⟨hMnonneg i, hM i⟩,
    fun i ψ => hs i (η i) (hηr i) ψ, hηuniform, fun i => ⟨hηL i, ?_⟩⟩
  refine (hηL i).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ (hden i)).mpr
  nlinarith [mul_nonneg (hq i).le (hMnonneg i)]

/-! ## `C¹` cutoffs and integration by parts for smooth functions -/

/-- A `C¹` cutoff equal to one on a compact set inside an open set, from the smooth one. -/
theorem smooth_compact_cutoff_one {d : ℕ} {K U : Set (E d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E d → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) := by
  obtain ⟨f, hf, h⟩ := smooth_compact_cutoff_infty hK hU hKU
  exact ⟨f, hf.of_le (by exact_mod_cast le_top), h⟩

/-- A continuous function times a compactly supported test function inside `Ω` is integrable. -/
theorem mollify_integrable_mul_test {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {f g : E d → ℝ} (hf : ContinuousOn f Ω)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ω) :
    Integrable (fun x => f x * g x) := by
  exact ((hf.mul hg.continuousOn).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left

/-- Integration by parts of a `C¹` function against the divergence of a test field. -/
theorem mollify_integral_mul_div {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (φ : UnitField d Ω) :
    (∫ x in Ω, u x * div φ.val x) = -(∫ x in Ω, fderiv ℝ u x (φ.val x)) := by
  have hr (i : Fin d) : ContDiff ℝ 1 (fun x => φ.val x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.regular
  have hc (i : Fin d) : HasCompactSupport (fun x => φ.val x i) :=
    φ.compact.comp_left (g := fun x : E d => x i) rfl
  have hs (i : Fin d) : tsupport (fun x => φ.val x i) ⊆ Ω :=
    (tsupport_comp_subset (g := fun x : E d => x i) rfl φ.val).trans φ.inside
  have hds (i : Fin d) : tsupport (fun x => coordDeriv (fun y => φ.val y i) i x) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans (hs i)
  have hdc (i : Fin d) : Continuous (fun x => coordDeriv (fun y => φ.val y i) i x) :=
    ((hr i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi (i : Fin d) : Integrable (fun x => u x * coordDeriv (fun y => φ.val y i) i x) :=
    mollify_integrable_mul_test hΩ hu.continuousOn (hdc i) ((hc i).fderiv_apply ℝ _) (hds i)
  have hui (i : Fin d) : Integrable (fun x => coordDeriv u i x * φ.val x i) :=
    mollify_integrable_mul_test hΩ
      ((hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const)
      (hr i).continuous (hc i) (hs i)
  have hip (i : Fin d) :
      (∫ x, u x * coordDeriv (fun y => φ.val y i) i x) =
        -(∫ x, coordDeriv u i x * φ.val x i) := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hui i) (hdi i)
      (mollify_integrable_mul_test hΩ hu.continuousOn (hr i).continuous (hc i) (hs i))
      (fun x hx => (hu.differentiableOn (by simp) x (hs i hx)).differentiableAt
        (hΩ.mem_nhds (hs i hx)))
      (fun x _ => (hr i).differentiable (by simp) x)
  have hsum (x : E d) :
      (∑ i, coordDeriv u i x * φ.val x i) = fderiv ℝ u x (φ.val x) := by
    have h := congrArg (fderiv ℝ u x) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (φ.val x))
    simpa [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      coordDeriv, mul_comm] using h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp_rw [div, Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => hdi i)]
      simp_rw [hip]
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hui i)]
      simp_rw [hsum]
    · intro x hx
      have hz : φ.val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h))
      simp [hz]
  · intro x hx
    have hz (i : Fin d) : coordDeriv (fun y => φ.val y i) i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hds i h))
    simp [div, hz]

/-- For a C¹ function, the divergence-test variation is bounded by its integrated gradient norm. -/
theorem mollify_variation_le_lintegral_fderiv_norm {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    variation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
  refine iSup_le fun φ => ?_
  rw [mollify_integral_mul_div hΩ hu φ]
  calc
    ENNReal.ofReal (-(∫ x in Ω, fderiv ℝ u x (φ.val x))) ≤
        ‖∫ x in Ω, fderiv ℝ u x (φ.val x)‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    _ ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x (φ.val x)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (φ.bound x) (norm_nonneg _)).trans_eq (mul_one _)))

end

end AnalysisBase.BoundedVariation.SmoothVariationLemmas
