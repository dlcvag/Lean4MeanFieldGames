/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationBasic
import AnalysisBase.BoundedVariation.DeformationTensor
import AnalysisBase.BoundedVariation.DeformationShiftPrimitive
import AnalysisBase.BoundedVariation.SmoothVariationLemmas
import AnalysisBase.BoundedVariation.DeformationDuality
import AnalysisBase.BoundedVariation.BVTranslationEstimates

/-! # The directional shift estimate for bounded deformation

Step 4 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, second part. For a unit vector `ξ`,
the component `f = ⟪ξ, u⟫` of a field of bounded deformation has `∂_ξ f = ξᵀ ε(u) ξ`, a measure of
total mass at most `|ε(u)|(Ω)`. Hence its shift by `tξ` differs from `f` by at most
`t |ε(u)|(Ω)` in `L¹`, wherever the segments `[x, x + tξ]` stay in `Ω`.

* `shift_pairing_le`: the pairing of the shift difference with a smooth test function `ψ`,
  `|ψ| ≤ 1`, is at most `t |ε(u)|(Ω)`. The tensor is `Φᵢⱼ = ξᵢξⱼ Θ / t` with `Θ` the segment
  average of `ψ` (`segmentPrimitive`).
* `integral_shift_le`: the same bound for the `L¹(A)` norm of the shift difference over an open
  bounded set `A` with `A + [0, t]ξ ⊆ Ω`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- A linear form applied to `ξ` is the sum of its coordinate values weighted by the coordinates
of `ξ`. -/
theorem clm_apply_eq_sum_coord (L : E d →L[ℝ] ℝ) (ξ : E d) :
    L ξ = ∑ j, ξ j * L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ξ]
  simp [map_sum]

/-- The coordinate sum `∑ᵢ ξᵢ² = ‖ξ‖²`. -/
theorem sum_sq_coord (ξ : E d) : ∑ i, ξ i ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- The tensor `ξᵢξⱼ Θ / t` built from a function `Θ` with `|Θ| ≤ t`, as a test field on `Ω`. -/
noncomputable def shiftTensor {Ω : Set (E d)} {ξ : E d} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 < t)
    {Θ : E d → ℝ} (hs : ContDiff ℝ ∞ Θ) (hc : HasCompactSupport Θ) (hin : tsupport Θ ⊆ Ω)
    (hb : ∀ y, |Θ y| ≤ t) : SymUnitTensorField d Ω where
  val i j y := (ξ i * ξ j / t) * Θ y
  smooth i j := contDiff_const.mul hs
  compact i j := hc.comp_left (g := fun r : ℝ => (ξ i * ξ j / t) * r) (by simp)
  inside i j := (closure_mono fun y hy =>
    Function.mem_support.2 fun h => Function.mem_support.1 hy (by simp [h])).trans hin
  symm i j := by funext y; simp [mul_comm (ξ i) (ξ j)]
  bound y := by
    have h1 : ∀ i j, ((ξ i * ξ j / t) * Θ y) ^ 2 = (ξ i ^ 2 * ξ j ^ 2) * (Θ y / t) ^ 2 :=
      fun i j => by ring
    have hs1 : ∑ i, ξ i ^ 2 = 1 := by rw [sum_sq_coord, hξ]; norm_num
    have h2 : ∑ i, ∑ j, ((ξ i * ξ j / t) * Θ y) ^ 2 = (Θ y / t) ^ 2 := by
      simp_rw [h1, ← Finset.sum_mul]
      rw [← Finset.sum_mul_sum, hs1]
      simp
    rw [h2]
    have : |Θ y / t| ≤ 1 := by
      rw [abs_div, abs_of_pos ht, div_le_one ht]; exact hb y
    nlinarith [abs_nonneg (Θ y / t), sq_abs (Θ y / t)]

/-- **The pairing of a shift difference with a test function.** Let `u` be integrable on the open
set `Ω` with finite total deformation, `ξ` a unit vector, `t > 0`, and `ψ` smooth with compact
support and `|ψ| ≤ 1`, such that `z + sξ ∈ Ω` for all `z ∈ tsupport ψ` and `s ∈ [0, t]`. Then
`∫ (⟪ξ, u(x + tξ)⟫ - ⟪ξ, u(x)⟫) ψ(x) dx ≤ t |ε(u)|(Ω)`. -/
theorem shift_pairing_le {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hV : deformationVariation Ω u < ⊤)
    {ξ : E d} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 < t) {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hψ1 : ∀ x, |ψ x| ≤ 1)
    (hΩψ : ∀ z ∈ tsupport ψ, ∀ s ∈ Icc (0 : ℝ) t, z + s • ξ ∈ Ω) :
    ∫ x, (⟪ξ, u (x + t • ξ)⟫ - ⟪ξ, u x⟫) * ψ x ≤
      t * (deformationVariation Ω u).toReal := by
  set Θ := segmentPrimitive ξ t ψ with hΘ
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_segmentPrimitive ht.le hψ hc
  have hΘc : HasCompactSupport Θ := hasCompactSupport_segmentPrimitive ht.le hc
  have hΘin : tsupport Θ ⊆ Ω := (tsupport_segmentPrimitive_subset ht.le hc).trans
    (by rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩; exact hΩψ z hz s hs)
  have hΘb : ∀ y, |Θ y| ≤ t := abs_segmentPrimitive_le ht.le hψ1
  let Φ : SymUnitTensorField d Ω := shiftTensor hξ ht hΘs hΘc hΘin hΘb
  -- the integrable field and its component
  set ũ : E d → E d := Ω.indicator u with hũ
  have hũi : Integrable ũ := (integrable_indicator_iff hΩ.measurableSet).2 hu
  set f : E d → ℝ := fun x => ⟪ξ, ũ x⟫ with hf
  have hfi : Integrable f := (innerSL ℝ ξ).integrable_comp hũi
  have hψcont : Continuous ψ := hψ.continuous
  have hmul : ∀ (g : E d → ℝ), Integrable g → Integrable (fun x => g x * ψ x) := fun g hg =>
    hg.mul_bdd hψcont.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hψ1 x)
  have hmul' : ∀ (g : E d → ℝ), Integrable g → Integrable (fun x => g x * ψ (x - t • ξ)) :=
    fun g hg => hg.mul_bdd (hψcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hψ1 (x - t • ξ))
  have hfsh : Integrable (fun x => f (x + t • ξ)) :=
    (measurePreserving_add_right volume (t • ξ)).integrable_comp_of_integrable hfi
  -- step 1: replace `u` by its extension by zero
  have hstep1 : ∀ x, (⟪ξ, u (x + t • ξ)⟫ - ⟪ξ, u x⟫) * ψ x = (f (x + t • ξ) - f x) * ψ x := by
    intro x
    by_cases hx : ψ x = 0
    · simp [hx]
    · have hxt : x ∈ tsupport ψ := subset_tsupport _ hx
      have h0 : x ∈ Ω := by simpa using hΩψ x hxt 0 ⟨le_rfl, ht.le⟩
      have h1 : x + t • ξ ∈ Ω := hΩψ x hxt t ⟨ht.le, le_rfl⟩
      simp [hf, hũ, Set.indicator_of_mem h0, Set.indicator_of_mem h1]
  simp_rw [hstep1]
  -- step 2: move the shift onto `ψ`
  have hshift : ∫ x, f (x + t • ξ) * ψ x = ∫ y, f y * ψ (y - t • ξ) := by
    have := integral_add_right_eq_self (μ := volume) (fun y => f y * ψ (y - t • ξ)) (t • ξ)
    rw [← this]
    simp only [add_sub_cancel_right]
  have hsplit : ∫ x, (f (x + t • ξ) - f x) * ψ x = ∫ y, f y * (ψ (y - t • ξ) - ψ y) := by
    simp_rw [sub_mul, mul_sub]
    rw [integral_sub (hmul _ hfsh) (hmul _ hfi), integral_sub (hmul' _ hfi) (hmul _ hfi), hshift]
  rw [hsplit]
  -- step 3: the shift difference is the derivative of `Θ` along `ξ`
  have hder : ∀ y, f y * (ψ (y - t • ξ) - ψ y) = f y * fderiv ℝ Θ y ξ := fun y => by
    rw [hΘ, fderiv_segmentPrimitive ht.le hψ hc]
  simp_rw [hder]
  have hzero : ∀ y ∉ Ω, f y * fderiv ℝ Θ y ξ = 0 := fun y hy => by
    simp [hf, hũ, Set.indicator_of_notMem hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  -- step 4: identify with the pairing against `Φ`
  have hpair : ∀ y ∈ Ω, f y * fderiv ℝ Θ y ξ =
      t * ∑ i, ∑ j, u y i * coordDeriv (Φ.val i j) j y := fun y hy => by
    have hΘd : DifferentiableAt ℝ Θ y := (hΘs.differentiable (by simp)) y
    have hcd : ∀ i j, coordDeriv (Φ.val i j) j y = (ξ i * ξ j / t) * coordDeriv Θ j y :=
      fun i j => coordDeriv_const_mul _ hΘd j
    simp_rw [hcd]
    have e1 : fderiv ℝ Θ y ξ = ∑ j, ξ j * coordDeriv Θ j y := clm_apply_eq_sum_coord _ ξ
    have e2 : f y = ∑ i, u y i * ξ i := by
      simp [hf, hũ, Set.indicator_of_mem hy, PiLp.inner_apply, mul_comm]
    rw [e1, e2, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [setIntegral_congr_fun hΩ.measurableSet hpair, integral_const_mul]
  have hle : ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) ≤
      deformationVariation Ω u :=
    le_iSup (fun Φ : SymUnitTensorField d Ω =>
      ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x)) Φ
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal hV.ne).1 hle) ht.le

/-- **The shift estimate.** Let `u` be integrable on the open set `Ω` with finite total
deformation, `ξ` a unit vector and `t > 0`, and let `A` be a bounded open set with
`x + sξ ∈ Ω` for all `x ∈ A` and `s ∈ [0, t]`. Then
`∫_A |⟪ξ, u(x + tξ) - u(x)⟫| dx ≤ t |ε(u)|(Ω)`. -/
theorem integral_shift_le {Ω A : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hV : deformationVariation Ω u < ⊤)
    {ξ : E d} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 < t) (hA : IsOpen A)
    (hAb : Bornology.IsBounded A) (hAΩ : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) t, x + s • ξ ∈ Ω) :
    ∫ x in A, |⟪ξ, u (x + t • ξ)⟫ - ⟪ξ, u x⟫| ≤ t * (deformationVariation Ω u).toReal := by
  set ũ : E d → E d := Ω.indicator u with hũ
  have hũi : Integrable ũ := (integrable_indicator_iff hΩ.measurableSet).2 hu
  set f : E d → ℝ := fun x => ⟪ξ, ũ x⟫ with hf
  have hfi : Integrable f := (innerSL ℝ ξ).integrable_comp hũi
  have hfsh : Integrable (fun x => f (x + t • ξ)) :=
    (measurePreserving_add_right volume (t • ξ)).integrable_comp_of_integrable hfi
  set G : E d → ℝ := fun x => f (x + t • ξ) - f x with hG
  have hGi : Integrable G := hfsh.sub hfi
  have hGA : ∀ x ∈ A, G x = ⟪ξ, u (x + t • ξ)⟫ - ⟪ξ, u x⟫ := fun x hx => by
    have h0 : x ∈ Ω := by simpa using hAΩ x hx 0 ⟨le_rfl, ht.le⟩
    have h1 : x + t • ξ ∈ Ω := hAΩ x hx t ⟨ht.le, le_rfl⟩
    simp [hG, hf, hũ, Set.indicator_of_mem h0, Set.indicator_of_mem h1]
  rw [setIntegral_congr_fun hA.measurableSet fun x hx => by rw [← hGA x hx]]
  obtain ⟨R, hR⟩ := hAb.subset_closedBall (0 : E d)
  set w : E d → E d := fun x => A.indicator G x • ξ with hw
  have hwi : Integrable w := (hGi.indicator hA.measurableSet).smul_const ξ
  have hw0 : ∀ x, R < ‖x‖ → w x = 0 := fun x hx => by
    have : x ∉ A := fun hxA => by simpa using (not_le.2 hx) (by simpa using hR hxA)
    simp [hw, Set.indicator_of_notMem this]
  obtain ⟨ψ, hψd, hψc, -, hψn, hlim⟩ := exists_smooth_dual hwi hw0
  -- the pairing with each `ψ n`
  have hn : ∀ n, ∫ x in A, G x * ⟪ξ, ψ n x⟫ ≤ t * (deformationVariation Ω u).toReal := by
    intro n
    set ζ : E d → ℝ := fun x => ⟪ξ, ψ n x⟫ with hζ
    have hζs : ContDiff ℝ ∞ ζ := contDiff_const.inner ℝ (hψd n)
    have hζ1 : ∀ x, |ζ x| ≤ 1 := fun x => by
      have := abs_real_inner_le_norm ξ (ψ n x)
      rw [hξ, one_mul] at this
      exact this.trans (hψn n x)
    choose χ hχs hχc hχin hχb hχ1 using fun m : ℕ =>
      SmoothVariationLemmas.smooth_compact_cutoff_infty (isCompact_openExhaustion A m) hA
        (openExhaustion_subset A m)
    -- the pairing with `χ m ζ`
    have hm : ∀ m, ∫ x, G x * (χ m x * ζ x) ≤ t * (deformationVariation Ω u).toReal := by
      intro m
      have hsm : ContDiff ℝ ∞ (fun x => χ m x * ζ x) := (hχs m).mul hζs
      have hcm : HasCompactSupport (fun x => χ m x * ζ x) := (hχc m).mul_right
      have h1 : ∀ x, |χ m x * ζ x| ≤ 1 := fun x => by
        rw [abs_mul, abs_of_nonneg (hχb m x).1]
        calc χ m x * |ζ x| ≤ 1 * 1 := mul_le_mul (hχb m x).2 (hζ1 x) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h2 : ∀ z ∈ tsupport (fun x => χ m x * ζ x), ∀ s ∈ Icc (0 : ℝ) t, z + s • ξ ∈ Ω :=
        fun z hz s hs => hAΩ z (hχin m (tsupport_mul_subset_left hz)) s hs
      have := shift_pairing_le hΩ hu hV hξ ht hsm hcm h1 h2
      refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_)) this
      by_cases hx : χ m x * ζ x = 0
      · simp [hx]
      · have hxA : x ∈ A := hχin m (subset_tsupport _ (left_ne_zero_of_mul hx))
        simp only [← hGA x hxA]
    -- the limit as `m → ∞`
    have hlimm : Tendsto (fun m => ∫ x, G x * (χ m x * ζ x)) atTop
        (𝓝 (∫ x, A.indicator (fun x => G x * ζ x) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |G x|) (fun m => ?_) hGi.abs
        (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · exact hGi.aestronglyMeasurable.mul
          (((hχs m).continuous.mul hζs.continuous).aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul]
        have : |χ m x * ζ x| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hχb m x).1]
          calc χ m x * |ζ x| ≤ 1 * 1 := mul_le_mul (hχb m x).2 (hζ1 x) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc |G x| * |χ m x * ζ x| ≤ |G x| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |G x| := mul_one _
      · by_cases hx : x ∈ A
        · obtain ⟨m₀, hm₀⟩ := exists_subset_openExhaustion hA isCompact_singleton
            (singleton_subset_iff.2 hx)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop m₀] with m hm'
          have : χ m x = 1 := hχ1 m x (monotone_openExhaustion A hm' (hm₀ (mem_singleton x)))
          simp [this, Set.indicator_of_mem hx]
        · have : ∀ m, χ m x = 0 := fun m =>
            image_eq_zero_of_notMem_tsupport fun h => hx (hχin m h)
          simp [this, Set.indicator_of_notMem hx]
    rw [integral_indicator hA.measurableSet] at hlimm
    exact le_of_tendsto' hlimm hm
  -- the duality
  have hinner : ∀ n, ∫ x, ⟪w x, ψ n x⟫ = ∫ x in A, G x * ⟪ξ, ψ n x⟫ := fun n => by
    rw [← integral_indicator hA.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A
    · simp [hw, Set.indicator_of_mem hx, real_inner_smul_left]
    · simp [hw, Set.indicator_of_notMem hx]
  have hnorm : ∫ x, ‖w x‖ = ∫ x in A, |G x| := by
    rw [← integral_indicator hA.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A
    · simp [hw, Set.indicator_of_mem hx, norm_smul, hξ]
    · simp [hw, Set.indicator_of_notMem hx]
  rw [← hnorm]
  exact le_of_tendsto' hlim fun n => (hinner n).symm ▸ hn n

end AnalysisBase.BoundedVariation
