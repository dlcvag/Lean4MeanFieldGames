/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas
import AnalysisBase.BoundedVariation.CompactExhaustion

/-! # Smooth approximation estimates for the coarea formula

This module was split from `AnalysisBase.BoundedVariation.Coarea`. It holds the supporting
material for the coarea formula for `BV` functions: the bounded open exhaustion
`boundedOpenExhaustion` of an open set (beside the compact exhaustion `openExhaustion` of
`CompactExhaustion`),
the bound `∫⁻ ‖Df‖ ≤ variation U f`, the fact that mollification does not increase the variation,
and the smooth coarea upper bound `∫⁻ t, variation U {t < f} ≤ ∫⁻ ‖Df‖` for `C¹` functions
(Evans and Gariepy, §5.5, proof of Theorem 5.9). Declarations live in the namespace
`AnalysisBase.BoundedVariation.Coarea`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas

noncomputable section

namespace Coarea

/-! ### Divergence and superlevel-indicator helpers -/

/-- The divergence of a unit field is integrable on the whole space. -/
theorem integrable_div {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) :
    Integrable (div φ.val) volume :=
  (continuous_div_of_contDiff φ.regular).integrable_of_hasCompactSupport (mollify_compact_div φ)

/-- Superlevel-set indicators of an a.e. strongly measurable function are a.e. strongly
measurable. -/
theorem aestronglyMeasurable_superlevel_indicator {d : ℕ} {μ : Measure (E d)}
    {u : E d → ℝ} (hu : AEStronglyMeasurable u μ) (t : ℝ) :
    AEStronglyMeasurable (Set.indicator {x : E d | t < u x} (1 : E d → ℝ)) μ := by
  set u' : E d → ℝ := hu.mk u
  have hu'_meas : Measurable u' := hu.stronglyMeasurable_mk.measurable
  have h_set_meas : MeasurableSet {x : E d | t < u' x} :=
    measurableSet_lt measurable_const hu'_meas
  have h_ind_meas : Measurable (Set.indicator {x : E d | t < u' x} (1 : E d → ℝ)) :=
    measurable_one.indicator h_set_meas
  refine h_ind_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hu.ae_eq_mk] with x hx
  have h_iff : t < u' x ↔ t < u x := by rw [show u' x = u x from hx.symm]
  by_cases h : t < u x
  · have h' : t < u' x := h_iff.mpr h
    simp [h, h']
  · have h' : ¬ t < u' x := fun hc => h (h_iff.mp hc)
    simp [h, h']

/-- A superlevel-set indicator has norm at most one. -/
theorem norm_superlevel_indicator_le_one {d : ℕ} (u : E d → ℝ) (t : ℝ) (x : E d) :
    ‖Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x‖ ≤ 1 := by
  by_cases hx : t < u x <;> simp [hx]

/-! ### Open exhaustion and smooth variation identity -/

/-- Exhaustion of an open set by the bounded open sets
`ball 0 (m+1) \ cthickening (1/(m+2)) Ωᶜ`. -/
def boundedOpenExhaustion {d : ℕ} (Ω : Set (E d)) (m : ℕ) : Set (E d) :=
  Metric.ball (0 : E d) ((m : ℝ) + 1) \ Metric.cthickening (1 / ((m : ℝ) + 2)) Ωᶜ

/-- Each set of `boundedOpenExhaustion` is open. -/
theorem isOpen_boundedOpenExhaustion {d : ℕ} (Ω : Set (E d)) (m : ℕ) :
    IsOpen (boundedOpenExhaustion Ω m) :=
  Metric.isOpen_ball.sdiff Metric.isClosed_cthickening

/-- Each set of `boundedOpenExhaustion` is bounded. -/
theorem isBounded_boundedOpenExhaustion {d : ℕ} (Ω : Set (E d)) (m : ℕ) :
    Bornology.IsBounded (boundedOpenExhaustion Ω m) :=
  Metric.isBounded_ball.subset sdiff_subset

/-- Each set of `boundedOpenExhaustion` lies in `Ω`. -/
theorem boundedOpenExhaustion_subset {d : ℕ} (Ω : Set (E d)) (m : ℕ) :
    boundedOpenExhaustion Ω m ⊆ Ω := by
  intro x hx
  by_contra hxΩ
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  exact hx.2 (Metric.thickening_subset_cthickening _ Ωᶜ
    (Metric.self_subset_thickening hpos Ωᶜ hxΩ))

/-- `boundedOpenExhaustion Ω` is monotone in `m`. -/
theorem monotone_boundedOpenExhaustion {d : ℕ} (Ω : Set (E d)) :
    Monotone (boundedOpenExhaustion Ω) := by
  intro m n hmn x hx
  refine ⟨Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1) hx.1,
    fun h_th => hx.2 ?_⟩
  exact Metric.cthickening_mono
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2))
    Ωᶜ h_th

/-- Points of `boundedOpenExhaustion Ω m` stay in `Ω` after a translation by a small vector. -/
theorem boundedOpenExhaustion_sub_ball_subset {d : ℕ} (Ω : Set (E d)) (m : ℕ)
    {x y : E d} (hx : x ∈ boundedOpenExhaustion Ω m)
    (hy : y ∈ Metric.ball (0 : E d) (1 / ((m : ℝ) + 2))) :
    x - y ∈ Ω := by
  by_contra hx_sub
  refine hx.2 (Metric.thickening_subset_cthickening _ Ωᶜ
    (Metric.mem_thickening_iff.mpr ⟨x - y, hx_sub, ?_⟩))
  simpa [dist_eq_norm] using hy

/-- The compact exhaustion set `openExhaustion Ω m` lies in the bounded open exhaustion set
`boundedOpenExhaustion Ω m`. -/
theorem openExhaustion_subset_boundedOpenExhaustion {d : ℕ} (Ω : Set (E d)) (m : ℕ) :
    openExhaustion Ω m ⊆ boundedOpenExhaustion Ω m := by
  intro x hx
  refine ⟨Metric.closedBall_subset_ball (lt_add_one (m : ℝ)) hx.1, fun hx_cth => hx.2 ?_⟩
  refine Metric.cthickening_subset_thickening' (by positivity) ?_ Ωᶜ hx_cth
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private def gradVec {d : ℕ} (f : E d → ℝ) (x : E d) : E d :=
  ∑ i : Fin d, coordDeriv f i x • EuclideanSpace.single i 1

private theorem contDiff_gradVec {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradVec f) := by
  unfold gradVec coordDeriv
  refine ContDiff.sum fun i _ => ?_
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hi : ContDiff ℝ 1 (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hdf
  exact hi.smul contDiff_const

private theorem fderiv_eq_inner_gradVec {d : ℕ} (f : E d → ℝ) (x v : E d) :
    fderiv ℝ f x v = inner ℝ (gradVec f x) v := by
  have h := congrArg (fderiv ℝ f x) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v)
  have h1 : fderiv ℝ f x v = ∑ i : Fin d, v i * coordDeriv f i x := by
    simpa [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      coordDeriv] using h.symm
  rw [h1, gradVec, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [real_inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]

private theorem norm_fderiv_le_norm_gradVec {d : ℕ} (f : E d → ℝ) (x : E d) :
    ‖fderiv ℝ f x‖ ≤ ‖gradVec f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [Real.norm_eq_abs, fderiv_eq_inner_gradVec]
  exact abs_real_inner_le_norm (gradVec f x) v

private theorem lintegral_fderiv_norm_compact_le_variation {d : ℕ} {U K : Set (E d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E d → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫⁻ x in K, ENNReal.ofReal ‖fderiv ℝ f x‖) ≤ variation U f := by
  by_cases htop : variation U f = ⊤
  · simp [htop]
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf_cont : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    (hf1.continuous_fderiv one_ne_zero).norm
  have hdf_K : IntegrableOn (fun x => ‖fderiv ℝ f x‖) K :=
    hdf_cont.continuousOn.integrableOn_compact hK
  have h_lhs_eq : (∫⁻ x in K, ENNReal.ofReal ‖fderiv ℝ f x‖) =
      ENNReal.ofReal (∫ x in K, ‖fderiv ℝ f x‖) :=
    (ofReal_integral_eq_lintegral_ofReal hdf_K
      (Eventually.of_forall fun x => norm_nonneg _)).symm
  rw [h_lhs_eq, ← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨χ, hχ_reg, hχ_comp, hχ_supp, hχ_01, hχ_K⟩ := smooth_compact_cutoff_one hK hU hKU
  have hχ_int : IntegrableOn χ U :=
    (hχ_reg.continuous.integrable_of_hasCompactSupport hχ_comp).integrableOn
  set Vχ : ℝ := ∫ x in U, χ x
  have hVχ_nn : 0 ≤ Vχ := setIntegral_nonneg hU.measurableSet fun x _ => (hχ_01 x).1
  set δ : ℝ := ε / (Vχ + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  set G : E d → E d := gradVec f
  have hG_reg : ContDiff ℝ 1 G := contDiff_gradVec hf
  set S : E d → ℝ := fun x => Real.sqrt (‖G x‖ ^ 2 + δ ^ 2)
  have hS_pos : ∀ x, 0 < S x := fun x => Real.sqrt_pos.mpr (by positivity)
  have hS_reg : ContDiff ℝ 1 S := by
    refine (((contDiff_norm_sq ℝ).of_le le_top).comp hG_reg |>.add contDiff_const).sqrt
      fun x => ?_
    change ‖G x‖ ^ 2 + δ ^ 2 ≠ 0
    positivity
  let φ : UnitField d U :=
    { val := fun x => -(χ x / S x) • G x
      regular := ((hχ_reg.div hS_reg fun x => (hS_pos x).ne').neg).smul hG_reg
      compact := by
        refine HasCompactSupport.of_support_subset_isCompact hχ_comp fun x hx => ?_
        by_contra hnot
        have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hx (by simp [hχ0])
      inside := by
        refine Subset.trans (closure_mono fun x hx => ?_) hχ_supp
        by_contra hnot
        have hχ0 : χ x = 0 := Function.notMem_support.mp hnot
        exact hx (by simp [hχ0])
      bound := fun x => by
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (hχ_01 x).1, abs_of_pos (hS_pos x), div_mul_eq_mul_div,
          div_le_one (hS_pos x)]
        have hG_le : ‖G x‖ ≤ S x := by
          rw [← Real.sqrt_sq (norm_nonneg (G x))]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        calc χ x * ‖G x‖ ≤ 1 * ‖G x‖ :=
              mul_le_mul_of_nonneg_right (hχ_01 x).2 (norm_nonneg _)
          _ = ‖G x‖ := one_mul _
          _ ≤ S x := hG_le }
  have h_pair_le : ∫ x in U, f x * div φ.val x ≤ (variation U f).toReal := by
    have hle := le_iSup
      (fun ψ : UnitField d U => ENNReal.ofReal (∫ x in U, f x * div ψ.val x)) φ
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
  have h_ibp : (∫ x in U, f x * div φ.val x) =
      ∫ x in U, χ x * (‖G x‖ ^ 2 / S x) := by
    rw [mollify_integral_mul_div hU hf1.contDiffOn φ, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change -(fderiv ℝ f x (-(χ x / S x) • G x)) = χ x * (‖G x‖ ^ 2 / S x)
    rw [map_smul, fderiv_eq_inner_gradVec f x (G x), real_inner_self_eq_norm_sq]
    ring
  have h_pt : ∀ x, χ x * ‖fderiv ℝ f x‖ ≤ χ x * (‖G x‖ ^ 2 / S x) + δ * χ x := fun x => by
    have h1 : ‖fderiv ℝ f x‖ ≤ ‖G x‖ := norm_fderiv_le_norm_gradVec f x
    have h2 : ‖G x‖ - ‖G x‖ ^ 2 / S x ≤ δ := by
      have h_eq : ‖G x‖ - ‖G x‖ ^ 2 / S x = (‖G x‖ * S x - ‖G x‖ ^ 2) / S x := by
        rw [sub_div, mul_div_cancel_right₀ _ (hS_pos x).ne']
      rw [h_eq, div_le_iff₀ (hS_pos x)]
      have hS_le : S x ≤ ‖G x‖ + δ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖G x‖ + δ)]
        refine Real.sqrt_le_sqrt ?_
        have : 0 ≤ 2 * ‖G x‖ * δ := by positivity
        nlinarith
      have hG_le_S : ‖G x‖ ≤ S x := by
        rw [← Real.sqrt_sq (norm_nonneg (G x))]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      nlinarith [norm_nonneg (G x)]
    have h3 : χ x * ‖fderiv ℝ f x‖ ≤ χ x * (‖G x‖ ^ 2 / S x + δ) :=
      mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (hχ_01 x).1
    linarith
  have h_χdf_int : Integrable (fun x => χ x * ‖fderiv ℝ f x‖) (volume.restrict U) :=
    mollify_integrable_mul_test hU hdf_cont.continuousOn hχ_reg.continuous hχ_comp hχ_supp
      |>.congr (Eventually.of_forall fun x => mul_comm _ _) |>.integrableOn
  have h_rhs1_int : Integrable (fun x => χ x * (‖G x‖ ^ 2 / S x)) (volume.restrict U) := by
    have h_cont : Continuous (fun x => ‖G x‖ ^ 2 / S x) :=
      ((hG_reg.continuous.norm.pow 2).div hS_reg.continuous fun x => (hS_pos x).ne')
    exact (mollify_integrable_mul_test hU h_cont.continuousOn hχ_reg.continuous hχ_comp hχ_supp
      |>.congr (Eventually.of_forall fun x => mul_comm _ _)).integrableOn
  have h_K_le : (∫ x in K, ‖fderiv ℝ f x‖) ≤ ∫ x in U, χ x * ‖fderiv ℝ f x‖ := by
    have h_eq : (∫ x in K, ‖fderiv ℝ f x‖) = ∫ x in K, χ x * ‖fderiv ℝ f x‖ :=
      setIntegral_congr_fun hK.measurableSet fun x hx => by simp [hχ_K x hx]
    rw [h_eq]
    exact setIntegral_mono_set h_χdf_int
      (Eventually.of_forall fun x => mul_nonneg (hχ_01 x).1 (norm_nonneg _))
      hKU.eventuallyLE
  have h_U_le : (∫ x in U, χ x * ‖fderiv ℝ f x‖) ≤
      (∫ x in U, χ x * (‖G x‖ ^ 2 / S x)) + δ * Vχ := by
    have h_δχ_int : Integrable (fun x => δ * χ x) (volume.restrict U) := hχ_int.const_mul δ
    calc (∫ x in U, χ x * ‖fderiv ℝ f x‖)
        ≤ ∫ x in U, (χ x * (‖G x‖ ^ 2 / S x) + δ * χ x) :=
          integral_mono h_χdf_int (h_rhs1_int.add h_δχ_int) h_pt
      _ = (∫ x in U, χ x * (‖G x‖ ^ 2 / S x)) + ∫ x in U, δ * χ x :=
          integral_add h_rhs1_int h_δχ_int
      _ = (∫ x in U, χ x * (‖G x‖ ^ 2 / S x)) + δ * Vχ := by
          rw [integral_const_mul]
  have h_δV : δ * Vχ ≤ ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- For `C²` `f`, `∫⁻ ‖Df‖ ≤ variation U f` on an open set `U`. -/
theorem lintegral_fderiv_norm_le_variation {d : ℕ} {U : Set (E d)}
    (hU : IsOpen U) {f : E d → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖) ≤ variation U f := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg_meas : Measurable (fun x => ENNReal.ofReal ‖fderiv ℝ f x‖) :=
    ENNReal.measurable_ofReal.comp (hf1.continuous_fderiv one_ne_zero).norm.measurable
  set F : ℕ → E d → ℝ≥0∞ :=
    fun m => (openExhaustion U m).indicator (fun x => ENNReal.ofReal ‖fderiv ℝ f x‖)
  have hF_meas : ∀ m, AEMeasurable (F m) volume := fun m =>
    (hg_meas.indicator (isCompact_openExhaustion U m).measurableSet).aemeasurable
  have hF_mono : Monotone F := fun m n hmn x =>
    indicator_le_indicator_of_subset (monotone_openExhaustion U hmn) (fun _ => zero_le) x
  have h_supr : (fun x => ⨆ m, F m x) = U.indicator (fun x => ENNReal.ofReal ‖fderiv ℝ f x‖) := by
    ext x
    by_cases hx : x ∈ U
    · rw [← iUnion_openExhaustion hU, mem_iUnion] at hx
      rcases hx with ⟨m₀, hm₀⟩
      have hx' : x ∈ U := openExhaustion_subset U m₀ hm₀
      rw [indicator_of_mem hx']
      refine le_antisymm (iSup_le fun m => indicator_le_self _ _ x) ?_
      refine le_iSup_of_le m₀ ?_
      dsimp [F]
      rw [indicator_of_mem hm₀]
    · have h_not : ∀ m, x ∉ openExhaustion U m :=
        fun m hm => hx (openExhaustion_subset U m hm)
      simp [F, hx, h_not]
  rw [← lintegral_indicator hU.measurableSet, ← h_supr,
    lintegral_iSup' hF_meas (ae_of_all _ fun x m n hmn => hF_mono hmn x)]
  refine iSup_le fun m => ?_
  rw [lintegral_indicator (isCompact_openExhaustion U m).measurableSet]
  exact lintegral_fderiv_norm_compact_le_variation hU (isCompact_openExhaustion U m)
    (openExhaustion_subset U m) hf

/-! ### Variation bound for mollifications on interior open sets -/

/-- A mollification does not increase the variation: `variation U (η ⋆ u) ≤ variation Ω u`
whenever `U` stays in `Ω` after translations by `η.rOut`. -/
theorem variation_convolution_le {d : ℕ} {Ω U : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : MemBV Ω u)
    (η : ContDiffBump (0 : E d))
    (hU_sub : ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : E d) η.rOut, x - y ∈ Ω) :
    variation U
        ((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ω.indicator u)) ≤
      variation Ω u :=
  mollify_variation_le_ball hΩ.measurableSet subset_rfl hu.1 η hU_sub

/-! ### Smooth coarea upper bound via C¹ step approximation -/

private def smoothStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

private def smoothStepDeriv (s : ℝ) : ℝ :=
  max 0 (6 * s * (1 - s))

private theorem continuous_smoothStepDeriv : Continuous smoothStepDeriv :=
  continuous_const.max
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))

private theorem smoothStepDeriv_nonneg (s : ℝ) : 0 ≤ smoothStepDeriv s :=
  le_max_left 0 _

private theorem smoothStepDeriv_of_le_zero {s : ℝ} (hs : s ≤ 0) : smoothStepDeriv s = 0 :=
  max_eq_left (by nlinarith)

private theorem smoothStepDeriv_of_one_le {s : ℝ} (hs : 1 ≤ s) : smoothStepDeriv s = 0 :=
  max_eq_left (by nlinarith)

private theorem smoothStepDeriv_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    smoothStepDeriv s = 6 * s * (1 - s) :=
  max_eq_right (by nlinarith [hs.1, hs.2])

private theorem hasDerivAt_cubic (s : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * s * (1 - s)) s := by
  convert ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2) using 1
  ring

private theorem smoothStepDeriv_le_six (s : ℝ) : smoothStepDeriv s ≤ 6 := by
  unfold smoothStepDeriv
  refine max_le (by norm_num) ?_
  have : 6 - 6 * s * (1 - s) = 6 * (s - 1 / 2) ^ 2 + 9 / 2 := by ring
  linarith [sq_nonneg (s - 1 / 2)]

private theorem hasDerivAt_smoothStep (s : ℝ) :
    HasDerivAt smoothStep (smoothStepDeriv s) s := by
  rcases lt_trichotomy s 0 with hlt0 | rfl | hgt0
  · rw [smoothStepDeriv_of_le_zero hlt0.le]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt0] with x (hx : x < 0)
    simp [smoothStep, hx.le]
  · rw [smoothStepDeriv_of_le_zero le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun x (hx : x ≤ 0) => by simp [smoothStep, hx]) (by simp [smoothStep])
    · have hp : HasDerivWithinAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) 0 (Ici 0) 0 := by
        simpa using (hasDerivAt_cubic 0).hasDerivWithinAt
      refine hp.congr_of_eventuallyEq ?_ (by simp [smoothStep])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with x (hx0 : 0 ≤ x) (hx1 : x < 1)
      by_cases hx : x ≤ 0
      · have hx_eq : x = 0 := le_antisymm hx hx0
        subst hx_eq; simp [smoothStep]
      · simp [smoothStep, hx, not_le.mpr hx1]
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · rw [smoothStepDeriv_of_mem_Icc ⟨hgt0.le, hlt1.le⟩]
      refine (hasDerivAt_cubic s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
      simp [smoothStep, not_le.mpr hx.1, not_le.mpr hx.2]
    · rw [smoothStepDeriv_of_one_le le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have hp : HasDerivWithinAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) 0 (Iic 1) 1 := by
          simpa using (hasDerivAt_cubic 1).hasDerivWithinAt
        refine hp.congr_of_eventuallyEq ?_ (by norm_num [smoothStep])
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with x (hx1 : x ≤ 1) (hx0 : 0 < x)
        by_cases hx : 1 ≤ x
        · have hx_eq : x = 1 := le_antisymm hx1 hx
          subst hx_eq; norm_num [smoothStep]
        · simp [smoothStep, not_le.mpr hx0, hx]
      · refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (1 : ℝ)).congr
          (fun x (hx : 1 ≤ x) => by simp [smoothStep, show ¬ x ≤ 0 by linarith, hx])
          (by norm_num [smoothStep])
    · rw [smoothStepDeriv_of_one_le hgt1.le]
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with x (hx : 1 < x)
      simp [smoothStep, show ¬ x ≤ 0 by linarith, hx.le]

private theorem smoothStep_bounds (s : ℝ) : 0 ≤ smoothStep s ∧ smoothStep s ≤ 1 := by
  unfold smoothStep
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have h1' : 0 < s := not_le.mp h1
    have h2' : s < 1 := not_le.mp h2
    refine ⟨by nlinarith [sq_nonneg s], ?_⟩
    have : 1 - (3 * s ^ 2 - 2 * s ^ 3) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    nlinarith [sq_nonneg (1 - s)]

private theorem lintegral_smoothStepDeriv_shift (y : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t : ℝ, ENNReal.ofReal (r⁻¹ * smoothStepDeriv ((y - t) / r))) = 1 := by
  set g : ℝ → ℝ := fun t => r⁻¹ * smoothStepDeriv ((y - t) / r)
  have hg_cont : Continuous g :=
    continuous_const.mul
      (continuous_smoothStepDeriv.comp ((continuous_const.sub continuous_id).div_const r))
  have hg_nn : ∀ t, 0 ≤ g t := fun t =>
    mul_nonneg (inv_nonneg.mpr hr.le) (smoothStepDeriv_nonneg _)
  have hg_supp : Function.support g ⊆ Icc (y - r) y := by
    intro t ht
    by_contra hnot
    refine ht ?_
    dsimp [g]
    rcases not_and_or.mp hnot with h1 | h2
    · rw [smoothStepDeriv_of_one_le ((le_div_iff₀ hr).mpr (by linarith [not_le.mp h1])), mul_zero]
    · rw [smoothStepDeriv_of_le_zero
        ((div_nonpos_iff.mpr (Or.inr ⟨by linarith [not_le.mp h2], hr.le⟩))),
        mul_zero]
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hg_supp
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
  have h_eq_Ioc : (∫ t : ℝ, g t) = ∫ t in (y - r)..y, g t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    by_cases h_eq : t = y - r
    · subst h_eq
      change r⁻¹ * smoothStepDeriv ((y - (y - r)) / r) = 0
      rw [show (y - (y - r)) / r = 1 by rw [sub_sub_cancel]; exact div_self hr.ne',
        smoothStepDeriv_of_one_le le_rfl, mul_zero]
    · exact Function.notMem_support.mp fun hmem =>
        ht ⟨lt_of_le_of_ne (hg_supp hmem).1 (Ne.symm h_eq), (hg_supp hmem).2⟩
  have h_ftc : (∫ t in (y - r)..y, g t) = 1 := by
    have h_deriv : ∀ t ∈ uIcc (y - r) y,
        HasDerivAt (fun s : ℝ => -smoothStep ((y - s) / r)) (g t) t := by
      intro t _
      have h_in : HasDerivAt (fun s : ℝ => (y - s) / r) (-r⁻¹) t := by
        simpa [neg_div, one_div] using ((hasDerivAt_id t).const_sub y).div_const r
      have h_comp := (hasDerivAt_smoothStep ((y - t) / r)).comp t h_in
      have h_eq_d : g t = -(smoothStepDeriv ((y - t) / r) * -r⁻¹) := by dsimp [g]; ring
      rw [h_eq_d]
      exact h_comp.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hg_cont.intervalIntegrable _ _)]
    have h1 : (y - y) / r = 0 := by simp
    have h2 : (y - (y - r)) / r = 1 := by rw [sub_sub_cancel]; exact div_self hr.ne'
    rw [h1, h2]
    norm_num [smoothStep]
  rw [h_eq_Ioc, h_ftc, ENNReal.ofReal_one]

/-- Smooth coarea upper bound: for `C¹` `f` on a bounded open `U`,
`∫⁻ t, variation U {t < f} ≤ ∫⁻ ‖Df‖`. -/
theorem lintegral_variation_superlevel_le_fderiv {d : ℕ} {U : Set (E d)}
    (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f : E d → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫⁻ t : ℝ, variation U (Set.indicator {x : E d | t < f x} 1)) ≤
      ∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖ := by
  by_cases h_fin : (∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖) = ⊤
  · rw [h_fin]; exact le_top
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < r n := fun n => by positivity
  set g : ℕ → ℝ → E d → ℝ := fun n t x => smoothStep ((f x - t) / r n)
  have hg_fderiv : ∀ n t x,
      HasFDerivAt (g n t)
        (((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n)) • fderiv ℝ f x) x := by
    intro n t x
    have h_in : HasFDerivAt (fun y : E d => (r n)⁻¹ * (f y - t))
        ((r n)⁻¹ • fderiv ℝ f x) x :=
      ((hf.differentiable one_ne_zero x).hasFDerivAt.sub_const t).const_smul (r n)⁻¹
    have h_in' : HasFDerivAt (fun y : E d => (f y - t) / r n)
        ((r n)⁻¹ • fderiv ℝ f x) x := by
      simpa [div_eq_inv_mul] using h_in
    have h_comp : HasFDerivAt (g n t)
        ((ContinuousLinearMap.toSpanSingleton ℝ (smoothStepDeriv ((f x - t) / r n))).comp
          ((r n)⁻¹ • fderiv ℝ f x)) x := by
      change HasFDerivAt (smoothStep ∘ fun y => (f y - t) / r n) _ x
      exact (hasDerivAt_smoothStep ((f x - t) / r n)).hasFDerivAt.comp x h_in'
    have h_eq_f : ((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n)) • fderiv ℝ f x =
        (ContinuousLinearMap.toSpanSingleton ℝ (smoothStepDeriv ((f x - t) / r n))).comp
          ((r n)⁻¹ • fderiv ℝ f x) := by
      ext v
      simp
      ring
    rwa [h_eq_f]
  have hg_c1 : ∀ n t, ContDiff ℝ 1 (g n t) := by
    intro n t
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hg_fderiv n t x).differentiableAt, ?_⟩
    have h_eq : fderiv ℝ (g n t) =
        fun x => ((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n)) • fderiv ℝ f x := by
      ext x v; rw [(hg_fderiv n t x).fderiv]
    rw [h_eq]
    exact (continuous_const.mul
      (continuous_smoothStepDeriv.comp
        ((hf.continuous.sub continuous_const).div_const (r n)))).smul
      (hf.continuous_fderiv one_ne_zero)
  have hg_var_le : ∀ n t,
      variation U (g n t) ≤
        ∫⁻ x in U, ENNReal.ofReal ((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n)) *
          ENNReal.ofReal ‖fderiv ℝ f x‖ := by
    intro n t
    refine (mollify_variation_le_lintegral_fderiv_norm hU (hg_c1 n t).contDiffOn).trans ?_
    refine lintegral_mono fun x => ?_
    rw [(hg_fderiv n t x).fderiv, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (hr_pos n).le) (smoothStepDeriv_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (hr_pos n).le) (smoothStepDeriv_nonneg _))]
  have h_int_n : ∀ n,
      (∫⁻ t : ℝ, variation U (g n t)) ≤ ∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖ := by
    intro n
    calc (∫⁻ t : ℝ, variation U (g n t))
        ≤ ∫⁻ t : ℝ, ∫⁻ x in U,
            ENNReal.ofReal ((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n)) *
              ENNReal.ofReal ‖fderiv ℝ f x‖ := lintegral_mono (hg_var_le n)
      _ = ∫⁻ x in U, ∫⁻ t : ℝ,
            ENNReal.ofReal ((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n)) *
              ENNReal.ofReal ‖fderiv ℝ f x‖ := by
          rw [lintegral_lintegral_swap]
          exact ((ENNReal.measurable_ofReal.comp
            (continuous_const.mul (continuous_smoothStepDeriv.comp
              (((hf.continuous.comp continuous_snd).sub continuous_fst).div_const
                (r n)))).measurable).mul
            ((ENNReal.measurable_ofReal.comp
              (hf.continuous_fderiv one_ne_zero).norm.measurable).comp measurable_snd)).aemeasurable
      _ = ∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖ := by
          refine lintegral_congr fun x => ?_
          have h_meas_t : Measurable
              (fun t : ℝ => ENNReal.ofReal ((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n))) :=
            ENNReal.measurable_ofReal.comp
              (continuous_const.mul (continuous_smoothStepDeriv.comp
                ((continuous_const.sub continuous_id).div_const (r n)))).measurable
          rw [lintegral_mul_const _ h_meas_t,
            lintegral_smoothStepDeriv_shift (f x) (hr_pos n), one_mul]
  have hg_memBV : ∀ n t, MemBV U (g n t) := by
    intro n t
    have h_int : Integrable (g n t) (volume.restrict U) := by
      refine (integrableOn_const (C := (1 : ℝ)) hU_bdd.measure_lt_top.ne).mono'
        (hg_c1 n t).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (smoothStep_bounds _).1]
      exact (smoothStep_bounds _).2
    have h_var_lt : variation U (g n t) < ⊤ := by
      refine (hg_var_le n t).trans_lt ?_
      calc (∫⁻ x in U, ENNReal.ofReal ((r n)⁻¹ * smoothStepDeriv ((f x - t) / r n)) *
              ENNReal.ofReal ‖fderiv ℝ f x‖)
          ≤ ∫⁻ x in U, ENNReal.ofReal ((r n)⁻¹ * 6) * ENNReal.ofReal ‖fderiv ℝ f x‖ := by
            refine lintegral_mono fun x => mul_le_mul_of_nonneg_right ?_ zero_le
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (smoothStepDeriv_le_six _) (inv_nonneg.mpr (hr_pos n).le))
        _ = ENNReal.ofReal ((r n)⁻¹ * 6) * ∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr h_fin)
    exact ⟨h_int, h_var_lt⟩
  have h_lsc : ∀ t : ℝ,
      variation U (Set.indicator {x : E d | t < f x} 1) ≤
        Filter.liminf (fun n => variation U (g n t)) atTop := by
    intro t
    have h_ind_loc : LocallyIntegrableOn (Set.indicator {x : E d | t < f x} (1 : E d → ℝ)) U := by
      have h_int : IntegrableOn (Set.indicator {x : E d | t < f x} (1 : E d → ℝ)) U :=
        (integrableOn_const (C := (1 : ℝ)) hU_bdd.measure_lt_top.ne).mono'
          (aestronglyMeasurable_superlevel_indicator hf.continuous.aestronglyMeasurable t)
          (Eventually.of_forall fun x => norm_superlevel_indicator_le_one f t x)
      exact h_int.locallyIntegrableOn
    refine mollify_variation_lsc hU (fun n => hg_memBV n t) h_ind_loc ?_
    intro K hK _
    have h_meas_diff (n : ℕ) :
        Measurable (g n t - Set.indicator {x : E d | t < f x} (1 : E d → ℝ)) :=
      (hg_c1 n t).continuous.measurable.sub
        (measurable_one.indicator (measurableSet_lt measurable_const hf.continuous.measurable))
    simp_rw [eLpNorm_one_eq_lintegral_enorm (h_meas_diff _).aestronglyMeasurable]
    have h_zero : (0 : ℝ≥0∞) = ∫⁻ _x in K, 0 := by simp
    rw [h_zero]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞)) ?_ ?_ ?_ ?_
    · exact fun n => (h_meas_diff n).enorm
    · intro n
      refine Eventually.of_forall fun x => ?_
      change ‖g n t x - Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x‖ₑ ≤ 1
      rw [← ENNReal.ofReal_one, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_le]
      have hb := smoothStep_bounds ((f x - t) / r n)
      by_cases htf : t < f x
      · have hind : Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x = 1 := by simp [htf]
        rw [hind]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · have hind : Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x = 0 := by simp [htf]
        rw [hind]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · simp [hK.measure_lt_top.ne]
    · refine Eventually.of_forall fun x => ?_
      change Tendsto (fun n => ‖g n t x - Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x‖ₑ)
        atTop (𝓝 0)
      refine tendsto_const_nhds.congr' ?_
      by_cases htf : t < f x
      · obtain ⟨N, hN⟩ := exists_nat_ge (1 / (f x - t))
        filter_upwards [eventually_ge_atTop N] with n hn
        have h_ge1 : 1 ≤ (f x - t) / r n := by
          dsimp [r]
          rw [div_div_eq_mul_div, div_one]
          have h1 : 1 ≤ (N : ℝ) * (f x - t) :=
            (div_le_iff₀ (sub_pos.mpr htf)).mp hN
          have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast Nat.le_succ_of_le hn
          nlinarith [sub_pos.mpr htf]
        have h_val : g n t x = 1 := by
          simp [g, smoothStep, show ¬ (f x - t) / r n ≤ 0 by linarith, h_ge1]
        simp [h_val, htf]
      · filter_upwards with n
        have h_le0 : (f x - t) / r n ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp htf]) (hr_pos n).le
        have h_val : g n t x = 0 := by
          simp [g, smoothStep, h_le0]
        simp [h_val, htf]
  have h_meas_var (n : ℕ) : Measurable (fun t : ℝ => variation U (g n t)) := by
    have h_cont_step : Continuous smoothStep :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_smoothStep s).continuousAt
    have h_lsc_t : LowerSemicontinuous (fun t : ℝ => variation U (g n t)) := by
      refine lowerSemicontinuous_iSup fun φ => ?_
      refine (ENNReal.continuous_ofReal.comp ?_).lowerSemicontinuous
      refine continuous_iff_continuousAt.mpr fun t₀ => ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖div φ.val x‖) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun t =>
          (hg_c1 n t).continuous.aestronglyMeasurable.mul
            (continuous_div_of_contDiff φ.regular).aestronglyMeasurable
      · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
        rw [norm_mul, Real.norm_of_nonneg (smoothStep_bounds _).1]
        exact (mul_le_mul_of_nonneg_right (smoothStep_bounds _).2
          (norm_nonneg _)).trans_eq (one_mul _)
      · exact (integrable_div φ).norm.integrableOn
      · refine Eventually.of_forall fun x => ?_
        have h_cont_t : Continuous (fun t : ℝ => g n t x * div φ.val x) :=
          (h_cont_step.comp
            ((continuous_const.sub continuous_id).div_const (r n))).mul continuous_const
        exact h_cont_t.continuousAt
    exact h_lsc_t.measurable
  calc (∫⁻ t : ℝ, variation U (Set.indicator {x : E d | t < f x} 1))
      ≤ ∫⁻ t : ℝ, Filter.liminf (fun n => variation U (g n t)) atTop :=
        lintegral_mono h_lsc
    _ ≤ Filter.liminf (fun n => ∫⁻ t : ℝ, variation U (g n t)) atTop :=
        lintegral_liminf_le h_meas_var
    _ ≤ ∫⁻ x in U, ENNReal.ofReal ‖fderiv ℝ f x‖ := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall h_int_n).frequently

end Coarea

end

end AnalysisBase.BoundedVariation
