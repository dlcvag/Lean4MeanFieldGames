/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.DerivativeInterface

/-! # Weak convergence of derivatives under strict BV approximation

For a sequence of BV functions converging in `L¹(Ω)` whose total variations converge to the
variation of the limit, the representing derivative vector measures converge weakly against
every continuous compactly supported vector field on the ambient Euclidean space
(adapted from the proof of Theorem 5.4 in Evans and Gariepy, *Measure Theory and Fine
Properties of Functions*, revised edition, 2015, pp. 202–203). For `C¹` strict approximants,
the classical gradient pairings over `Ω` equal the vector-measure pairings and therefore
converge to the limit BV derivative measure pairing.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

/-! ### Pairing and cutoff helpers -/

set_option backward.isDefEq.respectTransparency.types false in
private theorem integral_innerSL_eq_sum {d : ℕ} (D : VectorMeasure (E d) (E d))
    [IsFiniteMeasure D.variation] {φ : E d → E d} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    (∫ᵛ x, φ x ∂[innerSL ℝ; D]) = ∑ i : Fin d, (∫ᵛ x, φ x i ∂•D) i := by
  classical
  have hφi : D.Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  let P : Fin d → E d →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let B : Fin d → E d →L[ℝ] E d →L[ℝ] ℝ := fun i =>
    ((ContinuousLinearMap.compL ℝ (E d) (E d) ℝ (P i)) ∘L
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d)) ∘L P i
  have hB : ∑ i, B i = (innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ) := by
    ext x y
    simp only [sum_apply]
    change ∑ i, B i x y = inner ℝ x y
    simp [B, P, PiLp.inner_apply, mul_comm]
  have hcoord (i : Fin d) :
      (∫ᵛ x, φ x i ∂•D) i = (∫ᵛ x, φ x ∂[B i; D]) := by
    have hψi : D.Integrable (fun x => φ x i) :=
      ((P i).continuous.comp hφ).integrable_of_hasCompactSupport
        (hφc.comp_left (g := fun x : E d => x i) rfl)
    change (P i) (∫ᵛ x, φ x i ∂•D) = _
    calc
      (P i) (∫ᵛ x, φ x i ∂•D) = ∫ᵛ x, φ x i ∂[(ContinuousLinearMap.compL ℝ (E d) (E d) ℝ (P i)) ∘L
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d); D] :=
        VectorMeasure.continuousLinearMap_apply_integral (μ := D) (f := fun x => φ x i)
          (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d)) (C := P i) hψi
      _ = ∫ᵛ x, φ x ∂[B i; D] :=
        VectorMeasure.integral_continuousLinearMap_comp (μ := D) (f := φ) (C := P i)
          (B := (ContinuousLinearMap.compL ℝ (E d) (E d) ℝ (P i)) ∘L
            (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d)) hφi
  rw [← hB, VectorMeasure.integral_finsetSum_cbm hφi]
  exact Finset.sum_congr rfl fun i _ => (hcoord i).symm

private theorem integral_field_pairing_of_contDiff {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)} (hD : HasBVGradient Ω u D)
    {φ : E d → E d} (hφr : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x * div φ x) = -(∫ᵛ x, φ x ∂[innerSL ℝ; D]) := by
  classical
  let ψ : Fin d → ScalarTest d Ω := fun i =>
    { val := fun x => φ x i, regular := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφr,
      compact := hφc.comp_left (g := fun x : E d => x i) rfl,
      inside := (tsupport_comp_subset (g := fun y : E d => y i) rfl φ).trans hφs }
  let : IsFiniteMeasure D.variation := ⟨hD.2.1⟩
  calc
    (∫ x in Ω, u x * div φ x) = ∑ i, ∫ x in Ω, u x * coordDeriv (ψ i).val i x := by
      simp_rw [div, Finset.mul_sum]; exact integral_finsetSum _ fun i _ => ((hD.2.2.2 (ψ i)).2 i).1
    _ = ∑ i, -(∫ᵛ x, (ψ i).val x ∂•D) i :=
      Finset.sum_congr rfl fun i _ => ((hD.2.2.2 (ψ i)).2 i).2
    _ = -(∫ᵛ x, φ x ∂[innerSL ℝ; D]) := by
      rw [Finset.sum_neg_distrib, integral_innerSL_eq_sum D hφr.continuous hφc]

private theorem compact_cutoff {d : ℕ} {K U : Set (E d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E d → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) := by
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V, hVo, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hWo).mem_nhdsSet.mpr (subset_inter hKU hKW))
  obtain ⟨f, hf, hfr, hfs, hfK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hVo hK.isClosed hKV
  refine ⟨f, hf, ?_, ?_, fun x => hfr (mem_range_self x), fun x hx => (hfK x).mp hx⟩
  · change IsCompact (closure (Function.support f)); rw [hfs]
    exact hWc.of_isClosed_subset isClosed_closure
      (hVU.trans (inter_subset_right.trans subset_closure))
  · change closure (Function.support f) ⊆ U; rw [hfs]; exact hVU.trans inter_subset_left

private theorem integrable_mul_coord {d : ℕ} {Ω : Set (E d)}
    {u f : E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin d) :
    Integrable (fun x => u x * coordDeriv f i x) (volume.restrict Ω) := by
  have hcont : Continuous (coordDeriv f i) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((hc.fderiv_apply ℝ _).isCompact_range hcont).isBounded.exists_norm_le
  simpa [mul_comm] using hu.bdd_mul hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => hC _ (mem_range_self x))

private theorem integrable_mul_div {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    {f : E d → E d} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (fun x => u x * div f x) (volume.restrict Ω) := by
  simp_rw [div, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_mul_coord hu
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf)
    (hfc.comp_left (g := fun x : E d => x i) rfl) i

private theorem gradient_mass_eq_variation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)} (hD : HasBVGradient Ω u D) :
    D.variation univ = variation Ω u :=
  (gradient_unique_mass hΩ hD hD).2

private theorem hasBVGradient_restrict_subset {d : ℕ} {U Ω : Set (E d)}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) : HasBVGradient U u (D.restrict U) := by
  let : IsFiniteMeasure D.variation := ⟨hD.2.1⟩
  have hvar : (D.restrict U).variation univ < ⊤ := by
    rw [VectorMeasure.variation_restrict hU.measurableSet, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ U)).trans_lt hD.2.1
  let : IsFiniteMeasure (D.restrict U).variation := ⟨hvar⟩
  refine ⟨IntegrableOn.mono_set hD.1 hUΩ, hvar, ?_, fun φ => ?_⟩
  · rw [VectorMeasure.variation_restrict hU.measurableSet,
      Measure.restrict_apply hU.measurableSet.compl]; simp
  · let φ' : ScalarTest d Ω := ⟨φ.val, φ.regular, φ.compact, φ.inside.trans hUΩ⟩
    refine ⟨φ.regular.continuous.integrable_of_hasCompactSupport φ.compact, fun i =>
      ⟨IntegrableOn.mono_set ((hD.2.2.2 φ').2 i).1 hUΩ, ?_⟩⟩
    have hds : tsupport (coordDeriv φ.val i) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ _).trans φ.inside
    have hint : (∫ x in U, u x * coordDeriv φ.val i x) =
        (∫ x in Ω, u x * coordDeriv φ.val i x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · intro x hx; simp [image_eq_zero_of_notMem_tsupport fun h => hx (hUΩ (hds h))]
      · intro x hx; simp [image_eq_zero_of_notMem_tsupport fun h => hx (hds h)]
    have hzero : ∀ x, x ∉ U → φ.val x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (φ.inside h)
    rw [hint, ((hD.2.2.2 φ').2 i).2,
      VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hU.measurableSet hzero]

private theorem gradient_variation_open_eq {d : ℕ} {U Ω : Set (E d)}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) : D.variation U = variation U u := by
  have h := gradient_mass_eq_variation hU (hasBVGradient_restrict_subset hU hUΩ hD)
  rwa [VectorMeasure.variation_restrict hU.measurableSet, Measure.restrict_apply_univ] at h

/-! ### Weak derivative convergence under strict BV convergence -/

private theorem tendsto_div_pairing {d : ℕ} {Ω : Set (E d)}
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ k, Integrable (u k) (volume.restrict Ω)) (hv : Integrable v (volume.restrict Ω))
    (hL1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    {ψ : E d → E d} (hψr : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ x in Ω, u k x * div ψ x) atTop (𝓝 (∫ x in Ω, v x * div ψ x)) := by
  have hg : Continuous (div ψ) := continuous_div_of_contDiff hψr
  obtain ⟨C₀, hC₀⟩ := (hψc.isCompact.image hg).isBounded.exists_norm_le
  let C : ℝ := max C₀ 0
  have hC (x : E d) : ‖div ψ x‖ ≤ C := by
    by_cases hx : x ∈ tsupport ψ
    · exact (hC₀ _ (mem_image_of_mem _ hx)).trans (le_max_left C₀ 0)
    · simp [div_eq_zero_of_notMem_tsupport_field hx, C]
  have hvp : Integrable (fun x => v x * div ψ x) (volume.restrict Ω) :=
    integrable_mul_div hv hψr hψc
  have hup (k : ℕ) : Integrable (fun x => u k x * div ψ x) (volume.restrict Ω) :=
    integrable_mul_div (hu k) hψr hψc
  apply tendsto_integral_of_L1 _ hvp.aestronglyMeasurable (Eventually.of_forall hup)
  have heq (k : ℕ) :
      (∫⁻ x in Ω, ‖u k x * div ψ x - v x * div ψ x‖ₑ) ≤
        ‖C‖ₑ * eLpNorm (u k - v) 1 (volume.restrict Ω) := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hu k).aestronglyMeasurable.sub hv.aestronglyMeasurable),
      ← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono fun x => ?_
    dsimp only; rw [← sub_mul, enorm_mul, mul_comm]
    exact mul_le_mul' (enorm_le_iff_norm_le.mpr ((hC x).trans (le_abs_self C))) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul hL1 (Or.inr (by simp) : (0 : ℝ≥0∞) ≠ 0 ∨ ‖C‖ₑ ≠ ⊤)))
    (fun _ => zero_le) heq

private theorem eventually_variation_sdiff_lt {d : ℕ} {Ω U : Set (E d)}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    {Du : ℕ → VectorMeasure (E d) (E d)} {Dv : VectorMeasure (E d) (E d)}
    (hu : ∀ k, HasBVGradient Ω (u k) (Du k)) (hv : HasBVGradient Ω v Dv)
    (hL1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (hvar : Tendsto (fun k => variation Ω (u k)) atTop (𝓝 (variation Ω v)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ((Du k).variation (Ω \ U)).toReal < (Dv.variation (Ω \ U)).toReal + δ := by
  have hDvU : Dv.variation U = variation U v := gradient_variation_open_eq hU hUΩ hv
  have hDvΩ : Dv.variation Ω = variation Ω v := gradient_variation_open_eq hΩ Subset.rfl hv
  have hDuΩ (k : ℕ) : (Du k).variation Ω = variation Ω (u k) :=
    gradient_variation_open_eq hΩ Subset.rfl (hu k)
  have hDuU (k : ℕ) : (Du k).variation U = variation U (u k) :=
    gradient_variation_open_eq hU hUΩ (hu k)
  have hfinDv : Dv.variation Ω ≠ ⊤ := ((measure_mono (subset_univ Ω)).trans_lt hv.2.1).ne
  have hfinDvU : Dv.variation U ≠ ⊤ := ((measure_mono (subset_univ U)).trans_lt hv.2.1).ne
  have hfinDvD : Dv.variation (Ω \ U) ≠ ⊤ :=
    ((measure_mono (subset_univ (Ω \ U))).trans_lt hv.2.1).ne
  have hfinDuU (k : ℕ) : (Du k).variation U ≠ ⊤ :=
    ((measure_mono (subset_univ U)).trans_lt (hu k).2.1).ne
  have hfinDuD (k : ℕ) : (Du k).variation (Ω \ U) ≠ ⊤ :=
    ((measure_mono (subset_univ (Ω \ U))).trans_lt (hu k).2.1).ne
  have hsplit (M : VectorMeasure (E d) (E d)) :
      M.variation Ω = M.variation U + M.variation (Ω \ U) := by
    conv_lhs => rw [← union_sdiff_cancel hUΩ]
    exact measure_union disjoint_sdiff_self_right (hΩ.measurableSet.diff hU.measurableSet)
  have hφ_ex : ∃ φ : UnitField d U,
      (Dv.variation U).toReal - δ / 2 < ∫ x in U, v x * div φ.val x := by
    by_contra! hle
    let φ₀ : UnitField d U :=
      { val := 0, regular := contDiff_const, compact := HasCompactSupport.zero,
        inside := by simp, bound := by simp }
    have hdiv₀ : div φ₀.val = 0 := by funext x; simp [φ₀, div, coordDeriv]
    have hpos : 0 ≤ (Dv.variation U).toReal - δ / 2 := by simpa [hdiv₀] using hle φ₀
    have hsup : variation U v ≤ ENNReal.ofReal ((Dv.variation U).toReal - δ / 2) :=
      iSup_le fun φ => ENNReal.ofReal_le_ofReal (hle φ)
    rw [← hDvU] at hsup
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
    rw [ENNReal.toReal_ofReal hpos] at htr; linarith
  obtain ⟨φ, hφ⟩ := hφ_ex
  have heq_int (w : E d → ℝ) :
      (∫ x in U, w x * div φ.val x) = (∫ x in Ω, w x * div φ.val x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro x hx; simp [div_eq_zero_of_notMem_tsupport_field fun h => hx (hUΩ (φ.inside h))]
    · intro x hx; simp [div_eq_zero_of_notMem_tsupport_field fun h => hx (φ.inside h)]
  have ht_pair : Tendsto (fun k => ∫ x in U, u k x * div φ.val x) atTop
      (𝓝 (∫ x in U, v x * div φ.val x)) := by
    simp_rw [heq_int]
    exact tendsto_div_pairing (fun k => (hu k).1) hv.1 hL1 φ.regular φ.compact
  have hev1 := ht_pair.eventually (lt_mem_nhds hφ)
  have ht_var : Tendsto (fun k => ((Du k).variation Ω).toReal) atTop
      (𝓝 ((Dv.variation Ω).toReal)) := by
    simp_rw [hDuΩ, hDvΩ]; exact (ENNReal.tendsto_toReal (hDvΩ ▸ hfinDv)).comp hvar
  have hev2 := ht_var.eventually (gt_mem_nhds (by linarith :
    (Dv.variation Ω).toReal < (Dv.variation Ω).toReal + δ / 2))
  filter_upwards [hev1, hev2] with k hk1 hk2
  have hle_k : ∫ x in U, u k x * div φ.val x ≤ ((Du k).variation U).toReal := by
    have h := le_iSup (fun ψ : UnitField d U => ENNReal.ofReal (∫ x in U, u k x * div ψ.val x)) φ
    rw [← variation, ← hDuU k] at h; exact (ENNReal.ofReal_le_iff_le_toReal (hfinDuU k)).mp h
  have hadd_v : (Dv.variation Ω).toReal =
      (Dv.variation U).toReal + (Dv.variation (Ω \ U)).toReal := by
    rw [hsplit Dv, ENNReal.toReal_add hfinDvU hfinDvD]
  have hadd_k : ((Du k).variation Ω).toReal =
      ((Du k).variation U).toReal + ((Du k).variation (Ω \ U)).toReal := by
    rw [hsplit (Du k), ENNReal.toReal_add (hfinDuU k) (hfinDuD k)]
  linarith

private theorem norm_integral_compl_cutoff_le {d : ℕ} {Ω U : Set (E d)}
    (hΩ : MeasurableSet Ω) (hU : MeasurableSet U)
    (M : VectorMeasure (E d) (E d)) [IsFiniteMeasure M.variation]
    (hsupp : M.variation Ωᶜ = 0) {ψ : E d → E d}
    (hψU : ∀ x ∈ U, ψ x = 0) {C : ℝ} (hC0 : 0 ≤ C) (hψC : ∀ x, ‖ψ x‖ ≤ C) :
    ‖∫ᵛ x, ψ x ∂[innerSL ℝ; M]‖ ≤ C * (M.variation (Ω \ U)).toReal := by
  have hae : ∀ᵐ x ∂M.variation, x ∈ Ω := by rw [ae_iff]; exact hsupp
  have hbound : ∀ᵐ x ∂M.variation,
      ‖ψ x‖ₑ ≤ (Ω \ U).indicator (fun _ => ENNReal.ofReal C) x := by
    filter_upwards [hae] with x hxΩ
    by_cases hxU : x ∈ U
    · simp [hxU, hψU x hxU]
    · have hxD : x ∈ Ω \ U := ⟨hxΩ, hxU⟩
      simp only [hxD, indicator_of_mem, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hψC x)
  have hle : ‖∫ᵛ x, ψ x ∂[innerSL ℝ; M]‖ₑ ≤ ENNReal.ofReal C * M.variation (Ω \ U) := calc
    ‖∫ᵛ x, ψ x ∂[innerSL ℝ; M]‖ₑ ≤
        ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ₑ * ∫⁻ x, ‖ψ x‖ₑ ∂M.variation :=
      VectorMeasure.enorm_integral_le_lintegral_enorm
    _ ≤ 1 * ∫⁻ x, (Ω \ U).indicator (fun _ => ENNReal.ofReal C) x ∂M.variation := by
      refine mul_le_mul' ?_ (lintegral_mono_ae hbound); rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (norm_innerSL_le (𝕜 := ℝ) (E := E d))
    _ = ENNReal.ofReal C * M.variation (Ω \ U) := by
      rw [one_mul, lintegral_indicator (hΩ.diff hU), setLIntegral_const]
  have hfin : ENNReal.ofReal C * M.variation (Ω \ U) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top M.variation _)
  have htr := ENNReal.toReal_mono hfin hle
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr

private theorem exists_open_sdiff_cutoff {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (Dv : VectorMeasure (E d) (E d)) [IsFiniteMeasure Dv.variation] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U : Set (E d)) (ζ : E d → ℝ),
      IsOpen U ∧ U ⊆ Ω ∧ (Dv.variation (Ω \ U)).toReal ≤ δ ∧
      ContDiff ℝ 1 ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧ (∀ x ∈ U, ζ x = 1) := by
  have hδ_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨K, hKΩ, hK, hKsmall⟩ :=
    hΩ.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top Dv.variation Ω) hδ_ne
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨U, hUo, hKU, hUΩW⟩ := hK.exists_isOpen_closure_subset
    ((hΩ.inter hWo).mem_nhdsSet.mpr (subset_inter hKΩ hKW))
  have hUcl_comp : IsCompact (closure U) :=
    hWc.of_isClosed_subset isClosed_closure (hUΩW.trans (inter_subset_right.trans subset_closure))
  have hUcl_Ω : closure U ⊆ Ω := hUΩW.trans inter_subset_left
  obtain ⟨ζ, hζr, hζc, hζs, hζb, hζU⟩ := compact_cutoff hUcl_comp hΩ hUcl_Ω
  have hDv_diff : (Dv.variation (Ω \ U)).toReal ≤ δ := by
    have hle : Dv.variation (Ω \ U) ≤ ENNReal.ofReal δ :=
      (measure_mono (sdiff_subset_sdiff_right hKU)).trans hKsmall.le
    simpa [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact ⟨U, ζ, hUo, subset_closure.trans hUcl_Ω, hDv_diff, hζr, hζc, hζs, hζb,
    fun x hx => hζU x (subset_closure hx)⟩

private theorem norm_add_sub_add_le (a₁ a₂ b₁ b₂ : ℝ) :
    ‖(a₁ + a₂) - (b₁ + b₂)‖ ≤ ‖a₁ - b₁‖ + (‖a₂‖ + ‖b₂‖) := by
  have h : (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by ring
  rw [h]; exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)

private theorem integral_split_cutoff {d : ℕ}
    (M : VectorMeasure (E d) (E d)) [IsFiniteMeasure M.variation]
    {ζ : E d → ℝ} {ψ : E d → E d}
    (hζr : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hψr : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    (∫ᵛ x, ψ x ∂[innerSL ℝ; M]) =
      (∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; M]) + (∫ᵛ x, ((1 - ζ x) • ψ x) ∂[innerSL ℝ; M]) := by
  have hadd : ψ = (fun x => ζ x • ψ x) + (fun x => (1 - ζ x) • ψ x) := by
    ext x i; change ψ x i = ζ x * ψ x i + (1 - ζ x) * ψ x i; ring
  conv_lhs => rw [hadd]
  exact VectorMeasure.integral_add
    ((hζr.smul hψr).continuous.integrable_of_hasCompactSupport hζc.smul_right)
    (((continuous_const.sub hζr.continuous).smul hψr.continuous).integrable_of_hasCompactSupport
      hψc.smul_left)

private theorem tendsto_weak_deriv_of_contDiff {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    {Du : ℕ → VectorMeasure (E d) (E d)} {Dv : VectorMeasure (E d) (E d)}
    (hu : ∀ k, HasBVGradient Ω (u k) (Du k)) (hv : HasBVGradient Ω v Dv)
    (hL1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (hvar : Tendsto (fun k => variation Ω (u k)) atTop (𝓝 (variation Ω v)))
    {ψ : E d → E d} (hψr : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ᵛ x, ψ x ∂[innerSL ℝ; Du k]) atTop (𝓝 (∫ᵛ x, ψ x ∂[innerSL ℝ; Dv])) := by
  let : IsFiniteMeasure Dv.variation := ⟨hv.2.1⟩
  let (k : ℕ) : IsFiniteMeasure (Du k).variation := ⟨(hu k).2.1⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right C₀ 1)
  have hψC (x : E d) : ‖ψ x‖ ≤ C := (hC₀ _ (mem_range_self x)).trans (le_max_left C₀ 1)
  let δ : ℝ := ε / (4 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨U, ζ, hUo, hUΩ, hDv_diff, hζr, hζc, hζs, hζb, hζU⟩ :=
    exists_open_sdiff_cutoff hΩ Dv hδ
  have hψ₁r : ContDiff ℝ 1 (fun x => ζ x • ψ x) := hζr.smul hψr
  have hψ₁c : HasCompactSupport (fun x => ζ x • ψ x) := hζc.smul_right
  have hψ₁s : tsupport (fun x => ζ x • ψ x) ⊆ Ω := (tsupport_smul_subset_left ζ ψ).trans hζs
  have hψ₂U (x : E d) (hx : x ∈ U) : (1 - ζ x) • ψ x = 0 := by simp [hζU x hx]
  have hψ₂C (x : E d) : ‖(1 - ζ x) • ψ x‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hζb x).2)]
    exact (mul_le_mul (sub_le_self 1 (hζb x).1) (hψC x) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul C)
  have ht₁ : Tendsto (fun k => ∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Du k]) atTop
      (𝓝 (∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Dv])) := by
    have heq_k (k : ℕ) : (∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Du k]) =
        -(∫ x in Ω, u k x * div (fun y => ζ y • ψ y) x) := by
      rw [integral_field_pairing_of_contDiff (hu k) hψ₁r hψ₁c hψ₁s, neg_neg]
    have heq_v : (∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Dv]) =
        -(∫ x in Ω, v x * div (fun y => ζ y • ψ y) x) := by
      rw [integral_field_pairing_of_contDiff hv hψ₁r hψ₁c hψ₁s, neg_neg]
    simp_rw [heq_k, heq_v]
    exact (tendsto_div_pairing (fun k => (hu k).1) hv.1 hL1 hψ₁r hψ₁c).neg
  have hev₁ := ht₁.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  have hev₂ := eventually_variation_sdiff_lt hΩ hUo hUΩ hu hv hL1 hvar hδ
  rcases (hev₁.and hev₂).exists_forall_of_atTop with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hk₁, hk₂⟩ := hN k hk
  rw [dist_eq_norm] at hk₁
  have hb_v : ‖∫ᵛ x, ((1 - ζ x) • ψ x) ∂[innerSL ℝ; Dv]‖ ≤ C * δ :=
    (norm_integral_compl_cutoff_le hΩ.measurableSet hUo.measurableSet Dv hv.2.2.1
      hψ₂U hC_pos.le hψ₂C).trans (mul_le_mul_of_nonneg_left hDv_diff hC_pos.le)
  have hb_k : ‖∫ᵛ x, ((1 - ζ x) • ψ x) ∂[innerSL ℝ; Du k]‖ ≤ C * (δ + δ) :=
    (norm_integral_compl_cutoff_le hΩ.measurableSet hUo.measurableSet (Du k) (hu k).2.2.1
      hψ₂U hC_pos.le hψ₂C).trans
      (mul_le_mul_of_nonneg_left (hk₂.le.trans (add_le_add_left hDv_diff δ)) hC_pos.le)
  rw [dist_eq_norm, integral_split_cutoff (Du k) hζr hζc hψr hψc,
    integral_split_cutoff Dv hζr hζc hψr hψc]
  calc
    ‖((∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Du k]) + (∫ᵛ x, ((1 - ζ x) • ψ x) ∂[innerSL ℝ; Du k])) -
        ((∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Dv]) + (∫ᵛ x, ((1 - ζ x) • ψ x) ∂[innerSL ℝ; Dv]))‖ ≤
        ‖(∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Du k]) - (∫ᵛ x, (ζ x • ψ x) ∂[innerSL ℝ; Dv])‖ +
          (‖∫ᵛ x, ((1 - ζ x) • ψ x) ∂[innerSL ℝ; Du k]‖ +
            ‖∫ᵛ x, ((1 - ζ x) • ψ x) ∂[innerSL ℝ; Dv]‖) :=
      norm_add_sub_add_le _ _ _ _
    _ < ε / 4 + (C * (δ + δ) + C * δ) :=
      add_lt_add_of_lt_of_le hk₁ (add_le_add hb_k hb_v)
    _ = ε := by dsimp [δ]; field_simp [hC_pos.ne']; ring

private theorem exists_contDiff_hasCompactSupport_dist_le {d : ℕ}
    {φ : E d → E d} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : E d → E d, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ ∀ x, ‖φ x - ψ x‖ ≤ η := by
  have huc : UniformContinuous φ := hφc.uniformContinuous_of_continuous hφ
  obtain ⟨r, hr, hdist⟩ := Metric.uniformContinuous_iff.mp huc η hη
  let B : ContDiffBump (0 : E d) :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  let ψ : E d → E d := B.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  refine ⟨ψ, ?_, B.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφc,
    fun x => ?_⟩
  · exact HasCompactSupport.contDiff_convolution_left _
      B.hasCompactSupport_normed B.contDiff_normed hφ.locallyIntegrable
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact B.dist_normed_convolution_le hφ.aestronglyMeasurable fun y hy => (hdist hy).le

/-- **Strict BV convergence implies weak convergence of derivative measures** (adapted from the
proof of Theorem 5.4 in Evans and Gariepy, *Measure Theory and Fine Properties of Functions*,
revised edition, 2015, pp. 202–203): if `u k → v` in `L¹(Ω)` and
`variation Ω (u k) → variation Ω v`, then the representing derivative vector measures `Du k`
converge weakly to `Dv` against every continuous compactly supported vector field `φ` on `E d`. -/
theorem strict_convergence_weak_derivatives {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    {Du : ℕ → VectorMeasure (E d) (E d)} {Dv : VectorMeasure (E d) (E d)}
    (hu : ∀ k, HasBVGradient Ω (u k) (Du k)) (hv : HasBVGradient Ω v Dv)
    (hL1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (hvar : Tendsto (fun k => variation Ω (u k)) atTop (𝓝 (variation Ω v)))
    {φ : E d → E d} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∀ k, (Du k).Integrable φ) ∧ Dv.Integrable φ ∧
      Tendsto (fun k => ∫ᵛ x, φ x ∂[innerSL ℝ; Du k]) atTop
        (𝓝 (∫ᵛ x, φ x ∂[innerSL ℝ; Dv])) := by
  let : IsFiniteMeasure Dv.variation := ⟨hv.2.1⟩
  let (k : ℕ) : IsFiniteMeasure (Du k).variation := ⟨(hu k).2.1⟩
  have hDu_int (k : ℕ) : (Du k).Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hDv_int : Dv.Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  refine ⟨hDu_int, hDv_int, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (Dv.variation univ).toReal + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  let η : ℝ := ε / (4 * M)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨ψ, hψr, hψc, hψ_dist⟩ := exists_contDiff_hasCompactSupport_dist_le hφ hφc hη
  have ht_ψ := tendsto_weak_deriv_of_contDiff hΩ hu hv hL1 hvar hψr hψc
  have hev_ψ : ∀ᶠ k in atTop,
      ‖(∫ᵛ x, ψ x ∂[innerSL ℝ; Du k]) - (∫ᵛ x, ψ x ∂[innerSL ℝ; Dv])‖ < ε / 2 := by
    simpa [dist_eq_norm] using Metric.tendsto_atTop.mp ht_ψ (ε / 2) (half_pos hε)
  have ht_mass : Tendsto (fun k => ((Du k).variation univ).toReal) atTop
      (𝓝 ((Dv.variation univ).toReal)) := by
    have heq_k (k : ℕ) : (Du k).variation univ = variation Ω (u k) :=
      gradient_mass_eq_variation hΩ (hu k)
    have heq_v : Dv.variation univ = variation Ω v := gradient_mass_eq_variation hΩ hv
    simp_rw [heq_k, heq_v]
    exact (ENNReal.tendsto_toReal (heq_v ▸ hv.2.1.ne)).comp hvar
  have hev_mass : ∀ᶠ k in atTop, ((Du k).variation univ).toReal < M :=
    ht_mass.eventually (gt_mem_nhds (lt_add_one _))
  rcases (hev_ψ.and hev_mass).exists_forall_of_atTop with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hk_ψ, hk_mass⟩ := hN k hk
  have hdiff_bound (μ : VectorMeasure (E d) (E d)) [IsFiniteMeasure μ.variation] :
      ‖(∫ᵛ x, φ x ∂[innerSL ℝ; μ]) - (∫ᵛ x, ψ x ∂[innerSL ℝ; μ])‖ ≤
        η * (μ.variation univ).toReal := by
    rw [← VectorMeasure.integral_sub
      (hφ.integrable_of_hasCompactSupport hφc)
      (hψr.continuous.integrable_of_hasCompactSupport hψc)]
    calc
      ‖∫ᵛ x, (φ - ψ) x ∂[innerSL ℝ; μ]‖ ≤
          η * ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ * μ.variation.real univ :=
        VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall hψ_dist)
      _ ≤ η * 1 * (μ.variation univ).toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_innerSL_le (𝕜 := ℝ) (E := E d)) hη.le)
          ENNReal.toReal_nonneg
      _ = η * (μ.variation univ).toReal := by ring
  have hb_v : ‖(∫ᵛ x, φ x ∂[innerSL ℝ; Dv]) - (∫ᵛ x, ψ x ∂[innerSL ℝ; Dv])‖ ≤ η * M :=
    (hdiff_bound Dv).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le)
  have hb_k : ‖(∫ᵛ x, φ x ∂[innerSL ℝ; Du k]) - (∫ᵛ x, ψ x ∂[innerSL ℝ; Du k])‖ ≤ η * M :=
    (hdiff_bound (Du k)).trans (mul_le_mul_of_nonneg_left hk_mass.le hη.le)
  have hηM : η * M = ε / 4 := by dsimp [η]; field_simp [hM_pos.ne']
  have htri (a₁ a₂ b₁ b₂ : ℝ) : ‖a₁ - b₁‖ ≤ ‖a₁ - a₂‖ + ‖a₂ - b₂‖ + ‖b₁ - b₂‖ := by
    have h : a₁ - b₁ = (a₁ - a₂) + (a₂ - b₂) - (b₁ - b₂) := by ring
    rw [h]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [dist_eq_norm]
  have hle := htri (∫ᵛ x, φ x ∂[innerSL ℝ; Du k]) (∫ᵛ x, ψ x ∂[innerSL ℝ; Du k])
    (∫ᵛ x, φ x ∂[innerSL ℝ; Dv]) (∫ᵛ x, ψ x ∂[innerSL ℝ; Dv])
  linarith

end

end AnalysisBase.BoundedVariation
