/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas

/-!
# Smooth Sobolev inequality and its approximations

This file was split from `AnalysisBase.BoundedVariation.SobolevInequalities`. It holds the smooth
part of Theorem 5.10(i) of Evans and Gariepy (`evansgariepy2015`, Section 5.6.1): the bound of
`∫ |∇u|` by the variation `V(u)` for `C²` functions, the cutoff approximation by compactly
supported `C¹` functions, and the Gagliardo–Nirenberg–Sobolev inequality `smooth_sobolev_inequality`
for integrable `C²` functions. The BV statement `bv_sobolev_inequality` is in
`AnalysisBase.BoundedVariation.SobolevInequalities`.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas

noncomputable section

/-! ### Section 1: Smooth gradient bound by variation and mollification contraction -/

private theorem integral_mul_div_of_contDiff {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (φ : UnitField d Ω) :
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
    (hu.continuous.mul (hdc i)).integrable_of_hasCompactSupport ((hc i).fderiv_apply ℝ _).mul_left
  have hui (i : Fin d) : Integrable (fun x => coordDeriv u i x * φ.val x i) :=
    (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hr i).continuous).integrable_of_hasCompactSupport (hc i).mul_left
  have hip (i : Fin d) :
      (∫ x, u x * coordDeriv (fun y => φ.val y i) i x) =
        -(∫ x, coordDeriv u i x * φ.val x i) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hui i) (hdi i)
      ((hu.continuous.mul (hr i).continuous).integrable_of_hasCompactSupport (hc i).mul_left)
      (fun x _ => hu.differentiable (by simp) x)
      (fun x _ => (hr i).differentiable (by simp) x)
  have hsum (x : E d) :
      (∑ i, coordDeriv u i x * φ.val x i) = fderiv ℝ u x (φ.val x) := by
    have h := congrArg (fderiv ℝ u x) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (φ.val x))
    simpa [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      coordDeriv, mul_comm] using h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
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

private theorem reg_norm_div_le_one (t δ : ℝ) (hδ : 0 < δ) :
    |t| * (Real.sqrt (t ^ 2 + δ ^ 2))⁻¹ ≤ 1 := by
  have hpos : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [ ← div_eq_mul_inv, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

private theorem sub_le_reg_norm_sq {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    t - δ ≤ t ^ 2 * (Real.sqrt (t ^ 2 + δ ^ 2))⁻¹ := by
  have hpos : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have hle : Real.sqrt (t ^ 2 + δ ^ 2) ≤ t + δ := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ t + δ)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rcases le_or_gt (t - δ) 0 with hneg | hpos'
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hpos.le) (sq_nonneg t)
  · nlinarith

/-- For a `C²` function `u` and balls `B(x₀, r) ⊆ B(x₀, R)` with `closedBall x₀ R ⊆ Ω`, the
`L¹` norm of `∇u` on `B(x₀, r)` is bounded by the variation `V_Ω(u)`. -/
theorem lintegral_fderiv_ball_le_variation {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : ContDiff ℝ 2 u) (x₀ : E d) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRΩ : closedBall x₀ R ⊆ Ω) :
    (∫⁻ x in ball x₀ r, ‖fderiv ℝ u x‖ₑ) ≤ variation Ω u := by
  rcases eq_or_ne (variation Ω u) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  let ζ : ContDiffBump x₀ := ⟨r, R, hr, hrR⟩
  let G : E d → E d := fun x => (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ u x)
  have hG_smooth : ContDiff ℝ 1 G :=
    (InnerProductSpace.toDual ℝ (E d)).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hG_norm : ∀ x, ‖G x‖ = ‖fderiv ℝ u x‖ := fun x =>
    (InnerProductSpace.toDual ℝ (E d)).symm.norm_map (fderiv ℝ u x)
  have hG_apply : ∀ x v, fderiv ℝ u x v = inner ℝ (G x) v := fun x v => by
    simp [G]
  have h_for_δ : ∀ δ : ℝ, 0 < δ →
      ∫ x in ball x₀ r, (‖fderiv ℝ u x‖ - δ) ≤ (variation Ω u).toReal := by
    intro δ hδ
    let w : E d → ℝ := fun x => (Real.sqrt (‖G x‖ ^ 2 + δ ^ 2))⁻¹
    have hw_smooth : ContDiff ℝ 1 w := by
      have hsq : ContDiff ℝ 1 (fun x => ‖G x‖ ^ 2 + δ ^ 2) :=
        ((contDiff_norm_sq ℝ).comp hG_smooth).add contDiff_const
      have hsqrt : ContDiff ℝ 1 (fun x => Real.sqrt (‖G x‖ ^ 2 + δ ^ 2)) :=
        hsq.sqrt fun x => by positivity
      exact hsqrt.inv fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
    let ψ_val : E d → E d := fun x => -(ζ x * w x) • G x
    have hψ_reg : ContDiff ℝ 1 ψ_val :=
      (ζ.contDiff.mul hw_smooth).neg.smul hG_smooth
    have hψ_cpt : HasCompactSupport ψ_val := by
      refine HasCompactSupport.of_support_subset_isCompact ζ.hasCompactSupport.isCompact ?_
      intro x hx
      refine subset_tsupport ζ ?_
      intro hζ0
      exact hx (by simp [ψ_val, hζ0])
    have hψ_in : tsupport ψ_val ⊆ Ω := by
      refine (closure_mono ?_).trans (ζ.tsupport_eq.subset.trans hRΩ)
      intro x hx
      by_contra hζ0
      exact hx (by simp [ψ_val, Function.notMem_support.mp hζ0])
    have hψ_bnd : ∀ x, ‖ψ_val x‖ ≤ 1 := by
      intro x
      have hw_nonneg : 0 ≤ w x := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [
        show ‖ψ_val x‖ = |ζ x| * (‖G x‖ * w x) by
          simp only [ψ_val, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hw_nonneg]
          ring]
      have hζ_abs : |ζ x| ≤ 1 := abs_le.mpr ⟨by linarith [@ContDiffBump.nonneg _ _ _ _ x₀ ζ x],
        @ContDiffBump.le_one _ _ _ _ x₀ ζ x⟩
      have hGw : ‖G x‖ * w x ≤ 1 := by
        simpa [w, abs_of_nonneg (norm_nonneg (G x))] using reg_norm_div_le_one ‖G x‖ δ hδ
      calc |ζ x| * (‖G x‖ * w x)
          ≤ 1 * 1 := mul_le_mul hζ_abs hGw (mul_nonneg (norm_nonneg _) hw_nonneg) zero_le_one
        _ = 1 := mul_one 1
    let φ : UnitField d Ω := ⟨ψ_val, hψ_reg, hψ_cpt, hψ_in, hψ_bnd⟩
    have hibp := integral_mul_div_of_contDiff (hu.of_le (by norm_num)) φ
    have hpoint : ∀ x, -(fderiv ℝ u x (φ.val x)) = ζ x * (‖G x‖ ^ 2 * w x) := by
      intro x
      simp only [φ, ψ_val, map_smul, hG_apply x (G x), real_inner_self_eq_norm_sq,
        smul_eq_mul]
      ring
    have hnonneg : ∀ x, 0 ≤ -(fderiv ℝ u x (φ.val x)) := by
      intro x
      rw [hpoint x]
      have : 0 ≤ w x := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hζ_nn : 0 ≤ ζ x := ζ.nonneg
      positivity
    have hint_Ω : IntegrableOn (fun x => -(fderiv ℝ u x (φ.val x))) Ω volume := by
      have hcont : Continuous (fun x => -(fderiv ℝ u x (φ.val x))) := by
        simp_rw [hpoint]
        exact ζ.continuous.mul ((hG_smooth.continuous.norm.pow 2).mul hw_smooth.continuous)
      have hcpt : HasCompactSupport (fun x => -(fderiv ℝ u x (φ.val x))) := by
        refine HasCompactSupport.of_support_subset_isCompact ζ.hasCompactSupport.isCompact ?_
        intro x hx
        refine subset_tsupport ζ fun hζ0 => hx ?_
        dsimp
        rw [hpoint x, hζ0, zero_mul]
      exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn
    have hint_ball : IntegrableOn (fun x => ‖fderiv ℝ u x‖ - δ) (ball x₀ r) volume := by
      have hcont : Continuous (fun x => ‖fderiv ℝ u x‖ - δ) :=
        ((hu.of_le (by norm_num)).continuous_fderiv one_ne_zero).norm.sub continuous_const
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
        ball_subset_closedBall
    have hball_le : ∫ x in ball x₀ r, (‖fderiv ℝ u x‖ - δ) ≤
        ∫ x in Ω, -(fderiv ℝ u x (φ.val x)) := by
      have hsub : ball x₀ r ⊆ Ω :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall hrR.le).trans hRΩ)
      calc ∫ x in ball x₀ r, (‖fderiv ℝ u x‖ - δ)
          ≤ ∫ x in ball x₀ r, -(fderiv ℝ u x (φ.val x)) := by
            refine setIntegral_mono_on hint_ball (hint_Ω.mono_set hsub) measurableSet_ball ?_
            intro x hx
            rw [hpoint x, ζ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul, ← hG_norm x]
            exact sub_le_reg_norm_sq (norm_nonneg (G x)) hδ
        _ ≤ ∫ x in Ω, -(fderiv ℝ u x (φ.val x)) :=
            setIntegral_mono_set hint_Ω (Eventually.of_forall hnonneg)
              (Eventually.of_forall hsub)
    have hvar_le : ∫ x in Ω, u x * div φ.val x ≤ (variation Ω u).toReal := by
      have hle : ENNReal.ofReal (∫ x in Ω, u x * div φ.val x) ≤ variation Ω u :=
        le_iSup (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, u x * div ψ.val x)) φ
      exact ENNReal.ofReal_le_iff_le_toReal hfin |>.mp hle
    rw [← integral_neg] at hibp
    linarith
  have hint_norm : IntegrableOn (fun x => ‖fderiv ℝ u x‖) (ball x₀ r) volume := by
    have hcont : Continuous (fun x => ‖fderiv ℝ u x‖) :=
      ((hu.of_le (by norm_num)).continuous_fderiv one_ne_zero).norm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  have h_int_le : ∫ x in ball x₀ r, ‖fderiv ℝ u x‖ ≤ (variation Ω u).toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let V := volume.real (ball x₀ r)
    have hV_pos : 0 < V + 1 := by positivity
    let δ := ε / (V + 1)
    have hδ : 0 < δ := div_pos hε hV_pos
    have h1 := h_for_δ δ hδ
    rw [integral_sub hint_norm (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul] at h1
    have hδV : V * δ ≤ ε := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_iff₀ hV_pos]
      linarith
    linarith
  rw [← ENNReal.ofReal_toReal hfin,
    lintegral_congr fun x => (ofReal_norm (fderiv ℝ u x)).symm,
    ← ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h_int_le

/-- For a `C²` function `u`, the `L¹` norm of `∇u` over `ℝ^d` is bounded by `V_{ℝ^d}(u)`. -/
theorem lintegral_fderiv_univ_le_variation {d : ℕ}
    {u : E d → ℝ} (hu : ContDiff ℝ 2 u) :
    (∫⁻ x, ‖fderiv ℝ u x‖ₑ) ≤ variation univ u := by
  have hmono : Monotone (fun n : ℕ => (ball (0 : E d) ((n : ℝ) + 1)).indicator
      (fun x => ‖fderiv ℝ u x‖ₑ)) := by
    intro m n hmn x
    refine Set.indicator_le_indicator_of_subset (ball_subset_ball ?_) (fun _ => zero_le) x
    exact add_le_add_left (Nat.cast_le.mpr hmn) 1
  have hsup : (fun x : E d => ‖fderiv ℝ u x‖ₑ) =
      fun x => ⨆ n : ℕ, (ball (0 : E d) ((n : ℝ) + 1)).indicator (fun y => ‖fderiv ℝ u y‖ₑ) x := by
    funext x
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      have hx : x ∈ ball (0 : E d) ((n : ℝ) + 1) := by
        rw [mem_ball, dist_zero_right]
        linarith
      exact le_trans (by simp [Set.indicator_of_mem hx])
        (le_iSup (fun n : ℕ => (ball (0 : E d) ((n : ℝ) + 1)).indicator
          (fun y => ‖fderiv ℝ u y‖ₑ) x) n)
    · exact iSup_le fun n => Set.indicator_le_self _ _ x
  rw [hsup, lintegral_iSup (fun n => (hu.of_le (by norm_num)).continuous_fderiv one_ne_zero
    |>.measurable.enorm.indicator measurableSet_ball) hmono]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator measurableSet_ball]
  exact lintegral_fderiv_ball_le_variation hu 0 (by positivity)
    (lt_add_of_pos_right ((n : ℝ) + 1) one_pos) (subset_univ _)

/-! ### 2. Sobolev inequality on `ℝ^d` (Theorem 5.10(i)) -/

/-- For `d ≥ 2`, the dimension of `ℝ^d` and the conjugate exponent `d/(d-1)` are Hölder
conjugate. -/
theorem holderConjugate_conjExponent_dim {d : ℕ} (hd : 2 ≤ d) :
    NNReal.HolderConjugate (Module.finrank ℝ (E d)) (NNReal.conjExponent d) := by
  rw [finrank_euclideanSpace_fin]
  have hd1 : (1 : ℝ≥0) < (d : ℝ≥0) := by exact_mod_cast (show 1 < d by omega)
  exact NNReal.HolderConjugate.conjExponent hd1

/-- For `d ≥ 2`, the conjugate exponent of `d` as an extended nonnegative real is `d/(d-1)`. -/
theorem coe_conjExponent_dim_eq {d : ℕ} (hd : 2 ≤ d) :
    ((NNReal.conjExponent (d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1) := by
  have hd1 : (1 : ℝ≥0) < (d : ℝ≥0) := by exact_mod_cast (show 1 < d by omega)
  rw [NNReal.conjExponent, ENNReal.coe_div (tsub_pos_of_lt hd1).ne']
  rw [ENNReal.coe_sub, ENNReal.coe_natCast, ENNReal.coe_one]

private def cutoffScale (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹

private theorem cutoffScale_pos (m : ℕ) : 0 < cutoffScale m :=
  inv_pos.mpr (by positivity)

private def cutoffApprox {d : ℕ} (χ₀ : ContDiffBump (0 : E d)) (u : E d → ℝ) (m : ℕ) (x : E d) :
    ℝ :=
  χ₀ (cutoffScale m • x) * u x

private theorem contDiff_cutoffApprox {d : ℕ} (χ₀ : ContDiffBump (0 : E d))
    {u : E d → ℝ} (hu1 : ContDiff ℝ 1 u) (m : ℕ) :
    ContDiff ℝ 1 (cutoffApprox χ₀ u m) :=
  ((χ₀.contDiff (n := (1 : ℕ∞))).comp (contDiff_id.const_smul (cutoffScale m))).mul hu1

private theorem hasCompactSupport_cutoffApprox {d : ℕ} (χ₀ : ContDiffBump (0 : E d))
    (hχ₀_rOut : χ₀.rOut = 2) (u : E d → ℝ) (m : ℕ) :
    HasCompactSupport (cutoffApprox χ₀ u m) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E d) (2 * ((m : ℝ) + 1))) fun x hx => ?_
  by_contra hx_not
  rw [mem_closedBall, dist_zero_right, not_le] at hx_not
  have hnorm : 2 < ‖cutoffScale m • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cutoffScale_pos m)]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc (2 : ℝ) = ((m : ℝ) + 1)⁻¹ * (2 * ((m : ℝ) + 1)) := by field_simp
      _ < cutoffScale m * ‖x‖ := mul_lt_mul_of_pos_left hx_not (cutoffScale_pos m)
  have hχ0 : χ₀ (cutoffScale m • x) = 0 := by
    by_contra hne
    have hsupp : cutoffScale m • x ∈ Function.support χ₀ := Function.mem_support.mpr hne
    rw [χ₀.support_eq, hχ₀_rOut, mem_ball, dist_zero_right] at hsupp
    linarith
  exact hx (by simp [cutoffApprox, hχ0])

private theorem fderiv_cutoffApprox_enorm_le {d : ℕ} (χ₀ : ContDiffBump (0 : E d))
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ y, ‖fderiv ℝ χ₀ y‖ ≤ M)
    {u : E d → ℝ} (hu1 : ContDiff ℝ 1 u) (m : ℕ) (x : E d) :
    ‖fderiv ℝ (cutoffApprox χ₀ u m) x‖ₑ ≤
      ‖fderiv ℝ u x‖ₑ + ENNReal.ofReal (M * cutoffScale m) * ‖u x‖ₑ := by
  have hχ₀_diff : ContDiff ℝ 1 χ₀ := χ₀.contDiff
  have hχ_fderiv : HasFDerivAt (fun y => χ₀ (cutoffScale m • y))
      ((fderiv ℝ χ₀ (cutoffScale m • x)).comp
        (cutoffScale m • ContinuousLinearMap.id ℝ (E d))) x :=
    (hχ₀_diff.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (cutoffScale m))
  have hu_fderiv : HasFDerivAt u (fderiv ℝ u x) x :=
    (hu1.differentiable one_ne_zero x).hasFDerivAt
  have hv_fderiv : fderiv ℝ (cutoffApprox χ₀ u m) x =
      χ₀ (cutoffScale m • x) • fderiv ℝ u x +
        u x • ((fderiv ℝ χ₀ (cutoffScale m • x)).comp
          (cutoffScale m • ContinuousLinearMap.id ℝ (E d))) :=
    (hχ_fderiv.fun_mul hu_fderiv).fderiv
  have hχ_norm : ‖(fderiv ℝ χ₀ (cutoffScale m • x)).comp
      (cutoffScale m • ContinuousLinearMap.id ℝ (E d))‖ ≤ M * cutoffScale m := by
    calc ‖(fderiv ℝ χ₀ (cutoffScale m • x)).comp
          (cutoffScale m • ContinuousLinearMap.id ℝ (E d))‖
        ≤ ‖fderiv ℝ χ₀ (cutoffScale m • x)‖ *
            ‖cutoffScale m • ContinuousLinearMap.id ℝ (E d)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (cutoffScale m * 1) := by
          refine mul_le_mul (hM (cutoffScale m • x)) ?_ (norm_nonneg _) hM_nonneg
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cutoffScale_pos m)]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (cutoffScale_pos m).le
      _ = M * cutoffScale m := by ring
  have hχ_abs : |χ₀ (cutoffScale m • x)| ≤ 1 := abs_le.mpr
    ⟨by linarith [@ContDiffBump.nonneg _ _ _ _ (0 : E d) χ₀ (cutoffScale m • x)],
      @ContDiffBump.le_one _ _ _ _ (0 : E d) χ₀ (cutoffScale m • x)⟩
  have hreal : ‖fderiv ℝ (cutoffApprox χ₀ u m) x‖ ≤
      ‖fderiv ℝ u x‖ + (M * cutoffScale m) * ‖u x‖ := by
    rw [hv_fderiv]
    calc ‖χ₀ (cutoffScale m • x) • fderiv ℝ u x +
          u x • ((fderiv ℝ χ₀ (cutoffScale m • x)).comp
            (cutoffScale m • ContinuousLinearMap.id ℝ (E d)))‖
        ≤ ‖χ₀ (cutoffScale m • x) • fderiv ℝ u x‖ +
            ‖u x • ((fderiv ℝ χ₀ (cutoffScale m • x)).comp
              (cutoffScale m • ContinuousLinearMap.id ℝ (E d)))‖ :=
          norm_add_le _ _
      _ = |χ₀ (cutoffScale m • x)| * ‖fderiv ℝ u x‖ +
            ‖u x‖ * ‖(fderiv ℝ χ₀ (cutoffScale m • x)).comp
              (cutoffScale m • ContinuousLinearMap.id ℝ (E d))‖ := by
          simp [norm_smul]
      _ ≤ 1 * ‖fderiv ℝ u x‖ + ‖u x‖ * (M * cutoffScale m) :=
          add_le_add (mul_le_mul_of_nonneg_right hχ_abs (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hχ_norm (norm_nonneg _))
      _ = ‖fderiv ℝ u x‖ + (M * cutoffScale m) * ‖u x‖ := by ring
  have hMc_nonneg : 0 ≤ M * cutoffScale m := mul_nonneg hM_nonneg (cutoffScale_pos m).le
  calc ‖fderiv ℝ (cutoffApprox χ₀ u m) x‖ₑ
      = ENNReal.ofReal ‖fderiv ℝ (cutoffApprox χ₀ u m) x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖fderiv ℝ u x‖ + (M * cutoffScale m) * ‖u x‖) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ‖fderiv ℝ u x‖ +
          ENNReal.ofReal (M * cutoffScale m) * ENNReal.ofReal ‖u x‖ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hMc_nonneg (norm_nonneg _)),
          ENNReal.ofReal_mul hMc_nonneg]
    _ = ‖fderiv ℝ u x‖ₑ + ENNReal.ofReal (M * cutoffScale m) * ‖u x‖ₑ := by
        rw [ofReal_norm, ofReal_norm]

private theorem tendsto_cutoffApprox {d : ℕ} (χ₀ : ContDiffBump (0 : E d))
    (hχ₀_rIn : χ₀.rIn = 1) (u : E d → ℝ) (x : E d) :
    Tendsto (fun m => cutoffApprox χ₀ u m x) atTop (𝓝 (u x)) := by
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  refine ⟨N, fun m hm => ?_⟩
  have hm_gt : ‖x‖ < (m : ℝ) + 1 := by
    have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hmem : cutoffScale m • x ∈ closedBall (0 : E d) χ₀.rIn := by
    rw [hχ₀_rIn, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (cutoffScale_pos m)]
    change ((m : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hm_gt.le
  simp [cutoffApprox, χ₀.one_of_mem_closedBall hmem]

private theorem exists_cutoff_approx {d : ℕ} {u : E d → ℝ} (hu1 : ContDiff ℝ 1 u) :
    ∃ (v : ℕ → E d → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ m, ContDiff ℝ 1 (v m)) ∧
      (∀ m, HasCompactSupport (v m)) ∧
      (∀ m x, ‖fderiv ℝ (v m) x‖ₑ ≤
        ‖fderiv ℝ u x‖ₑ + ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ‖u x‖ₑ) ∧
      (∀ x, Tendsto (fun m => v m x) atTop (𝓝 (u x))) := by
  obtain ⟨χ₀, hχ₀_rIn, hχ₀_rOut⟩ :
      ∃ χ₀ : ContDiffBump (0 : E d), χ₀.rIn = 1 ∧ χ₀.rOut = 2 :=
    ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  have hχ₀_diff : ContDiff ℝ 1 χ₀ := χ₀.contDiff
  obtain ⟨M₀, hM₀⟩ := (χ₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ₀_diff.continuous_fderiv one_ne_zero)
  refine ⟨cutoffApprox χ₀ u, max M₀ 0, le_max_right M₀ 0,
    contDiff_cutoffApprox χ₀ hu1,
    hasCompactSupport_cutoffApprox χ₀ hχ₀_rOut u,
    fderiv_cutoffApprox_enorm_le χ₀ (le_max_right M₀ 0)
      (fun y => (hM₀ y).trans (le_max_left M₀ 0)) hu1,
    tendsto_cutoffApprox χ₀ hχ₀_rIn u⟩

/-- The Gagliardo–Nirenberg–Sobolev inequality for integrable `C²` functions on `ℝ^d`, with the
sharp-form constant of `eLpNormLESNormFDerivOneConst`. -/
theorem smooth_sobolev_inequality {d : ℕ} (hd : 2 ≤ d)
    {u : E d → ℝ} (hu : ContDiff ℝ 2 u) (hu_int : Integrable u volume) :
    eLpNorm u (NNReal.conjExponent d) volume ≤
      (eLpNormLESNormFDerivOneConst (volume : Measure (E d)) (NNReal.conjExponent d) : ℝ≥0∞) *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ := by
  have hp : NNReal.HolderConjugate (Module.finrank ℝ (E d)) (NNReal.conjExponent d) :=
    holderConjugate_conjExponent_dim hd
  obtain ⟨C0, hC0_def⟩ : ∃ C0 : ℝ≥0,
      C0 = eLpNormLESNormFDerivOneConst (volume : Measure (E d)) (NNReal.conjExponent d) :=
    ⟨_, rfl⟩
  rw [← hC0_def]
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  obtain ⟨v, M, _, hv_smooth, hv_cpt, hv_fderiv_le, hv_tendsto⟩ := exists_cutoff_approx hu1
  have hv_bound : ∀ m, eLpNorm (v m) (NNReal.conjExponent d) volume ≤
      (C0 : ℝ≥0∞) * ((∫⁻ x, ‖fderiv ℝ u x‖ₑ) +
        ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ∫⁻ x, ‖u x‖ₑ) := by
    intro m
    have hsob := eLpNorm_le_eLpNorm_fderiv_one (μ := (volume : Measure (E d)))
      (hv_smooth m) (hv_cpt m) hp
    rw [← hC0_def,
      eLpNorm_one_eq_lintegral_enorm
        ((hv_smooth m).continuous_fderiv one_ne_zero).aestronglyMeasurable]
      at hsob
    refine hsob.trans (mul_le_mul' le_rfl ?_)
    calc ∫⁻ x, ‖fderiv ℝ (v m) x‖ₑ
        ≤ ∫⁻ x, (‖fderiv ℝ u x‖ₑ + ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ‖u x‖ₑ) :=
          lintegral_mono (hv_fderiv_le m)
      _ = (∫⁻ x, ‖fderiv ℝ u x‖ₑ) + ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ∫⁻ x, ‖u x‖ₑ := by
          rw [lintegral_add_left
            ((hu1.continuous_fderiv one_ne_zero).measurable.enorm),
            lintegral_const_mul _ hu1.continuous.measurable.enorm]
  have hliminf := Lp.eLpNorm_lim_le_liminf_eLpNorm
    (p := (NNReal.conjExponent d : ℝ≥0∞)) (μ := (volume : Measure (E d)))
    (fun m => (hv_smooth m).continuous.aestronglyMeasurable) u
    hu1.continuous.aestronglyMeasurable (Eventually.of_forall hv_tendsto)
  have hrhs_tendsto : Tendsto (fun m : ℕ =>
      (C0 : ℝ≥0∞) * ((∫⁻ x, ‖fderiv ℝ u x‖ₑ) +
        ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ∫⁻ x, ‖u x‖ₑ))
      atTop (𝓝 ((C0 : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ)) := by
    have hc0 : Tendsto (fun m : ℕ => M * ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have hnat : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnat)
    have hof0 : Tendsto (fun m : ℕ => ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa using ENNReal.tendsto_ofReal hc0
    have hmul0 : Tendsto (fun m : ℕ => ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ∫⁻ x, ‖u x‖ₑ)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa using ENNReal.Tendsto.mul_const hof0 (Or.inr hu_int.2.ne)
    have hadd : Tendsto (fun m : ℕ =>
        (∫⁻ x, ‖fderiv ℝ u x‖ₑ) + ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ∫⁻ x, ‖u x‖ₑ)
        atTop (𝓝 (∫⁻ x, ‖fderiv ℝ u x‖ₑ)) := by
      simpa using tendsto_const_nhds.add hmul0
    exact ENNReal.Tendsto.const_mul hadd (Or.inr ENNReal.coe_ne_top)
  calc eLpNorm u (NNReal.conjExponent d) volume
      ≤ atTop.liminf (fun m : ℕ => eLpNorm (v m) (NNReal.conjExponent d) volume) := hliminf
    _ ≤ atTop.liminf (fun m : ℕ =>
          (C0 : ℝ≥0∞) * ((∫⁻ x, ‖fderiv ℝ u x‖ₑ) +
            ENNReal.ofReal (M * ((m : ℝ) + 1)⁻¹) * ∫⁻ x, ‖u x‖ₑ)) :=
        liminf_le_liminf (Eventually.of_forall hv_bound)
    _ = (C0 : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ := hrhs_tendsto.liminf_eq

end

end AnalysisBase.BoundedVariation
