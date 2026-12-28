/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.HarmonicUnimodal.Normalized

/-!
# Harmonic functions with unimodal boundary data have no critical points

If `f` is holomorphic on the unit disc and `u = Re f` extends continuously to the closed disc
with unimodal values on the circle, then `f'` has no zero in the disc (Kneser–Radó–Choquet type).
The case `z₀ = 0` is proved via the Cauchy–Fourier formula, and a Möbius automorphism of the disc
moves any `z₀` to `0`.

## Main declarations

* `PDEBase.Elliptic.holomorphic_unimodal_deriv_zero_ne_zero`
* `PDEBase.Elliptic.holomorphic_unimodal_deriv_ne_zero`
-/

noncomputable section

namespace PDEBase.Elliptic

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

/-- **Nonvanishing derivative at the origin**: if `f` is holomorphic on `ball 0 1` and its real
part `u` extends continuously to `closedBall 0 1` as a unimodal function on `sphere 0 1`, then
`deriv f 0 ≠ 0`. -/
theorem holomorphic_unimodal_deriv_zero_ne_zero {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1))
    (hu_re : ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re)
    (hu_uni : IsUnimodalOn u (sphere (0 : ℂ) 1)) :
    deriv f 0 ≠ 0 := by
  have hu_sph : ContinuousOn u (sphere (0 : ℂ) 1) := hu_cont.mono sphere_subset_closedBall
  obtain ⟨c₀, hLgt, hLlt⟩ := exists_median_level_sphere hu_sph
  obtain ⟨w₀, hw₀S, huw₀⟩ := exists_level_mem_sphere hu_sph hLgt hLlt
  have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.1 hw₀S
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hw₀_norm]; exact one_ne_zero)
  let rotHomeo : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun z => ⟨w₀ * z.1, by
        rw [mem_sphere_zero_iff_norm, norm_mul, hw₀_norm, one_mul]
        exact mem_sphere_zero_iff_norm.1 z.2⟩
      invFun := fun z => ⟨w₀⁻¹ * z.1, by
        rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hw₀_norm, inv_one, one_mul]
        exact mem_sphere_zero_iff_norm.1 z.2⟩
      left_inv := fun z => Subtype.ext (by simp [hw₀_ne])
      right_inv := fun z => Subtype.ext (by simp [hw₀_ne])
      continuous_toFun := by
        rw [continuous_induced_rng]; exact continuous_const.mul continuous_subtype_val
      continuous_invFun := by
        rw [continuous_induced_rng]; exact continuous_const.mul continuous_subtype_val }
  let f₁ : ℂ → ℂ := fun z => f (w₀ * z)
  let u₁ : ℂ → ℝ := fun z => u (w₀ * z)
  have hf₁ : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) :=
    hf.comp (differentiable_const w₀ |>.mul differentiable_id).differentiableOn fun z hz => by
      simpa [mem_ball, dist_zero_right, norm_mul, hw₀_norm] using hz
  have hu₁_cont : ContinuousOn u₁ (closedBall (0 : ℂ) 1) :=
    hu_cont.comp (continuous_const.mul continuous_id).continuousOn fun z hz => by
      simpa [mem_closedBall, dist_zero_right, norm_mul, hw₀_norm] using hz
  have hu₁_sph : ContinuousOn u₁ (sphere (0 : ℂ) 1) := hu₁_cont.mono sphere_subset_closedBall
  have hu₁_re : ∀ z ∈ ball (0 : ℂ) 1, u₁ z = (f₁ z).re := fun z hz =>
    hu_re (w₀ * z) (by simpa [mem_ball, dist_zero_right, norm_mul, hw₀_norm] using hz)
  have hu₁_uni : IsUnimodalOn u₁ (sphere (0 : ℂ) 1) :=
    hu_uni.comp_homeomorph rotHomeo (fun _ => rfl)
  have hu₁_1 : u₁ 1 = c₀ := by simpa [u₁] using huw₀
  have hw₀_exp : Complex.exp (w₀.arg * Complex.I) = w₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I w₀
    rwa [hw₀_norm, Complex.ofReal_one, one_mul] at h
  have hper_gt : Function.Periodic
      (fun θ : ℝ => if c₀ < u (Complex.exp (θ * Complex.I)) then (1 : ℝ) else 0) (2 * Real.pi) :=
    fun θ => by
      have hexp : Complex.exp ((θ + 2 * Real.pi : ℝ) * Complex.I) =
          Complex.exp (θ * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        simp [Complex.ofReal_mul]
      simp only [hexp]
  have hper_lt : Function.Periodic
      (fun θ : ℝ => if u (Complex.exp (θ * Complex.I)) < c₀ then (1 : ℝ) else 0) (2 * Real.pi) :=
    fun θ => by
      have hexp : Complex.exp ((θ + 2 * Real.pi : ℝ) * Complex.I) =
          Complex.exp (θ * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        simp [Complex.ofReal_mul]
      simp only [hexp]
  have hLgt₁ : circleLengthGt u₁ c₀ ≤ Real.pi := by
    have heq : circleLengthGt u₁ c₀ = circleLengthGt u c₀ := by
      rw [circleLengthGt, circleLengthGt, ← circleLength_periodic_shift hper_gt w₀.arg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hw : w₀ * Complex.exp (θ * Complex.I) =
          Complex.exp ((θ + w₀.arg : ℝ) * Complex.I) := calc
        w₀ * Complex.exp (θ * Complex.I)
            = Complex.exp (w₀.arg * Complex.I) * Complex.exp (θ * Complex.I) := by rw [hw₀_exp]
        _ = Complex.exp ((θ + w₀.arg : ℝ) * Complex.I) := by
          rw [← Complex.exp_add, Complex.ofReal_add, add_mul]; congr 1; ring
      simp only [u₁, hw]
    exact heq ▸ hLgt
  have hLlt₁ : circleLengthLt u₁ c₀ ≤ Real.pi := by
    have heq : circleLengthLt u₁ c₀ = circleLengthLt u c₀ := by
      rw [circleLengthLt, circleLengthLt, ← circleLength_periodic_shift hper_lt w₀.arg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hw : w₀ * Complex.exp (θ * Complex.I) =
          Complex.exp ((θ + w₀.arg : ℝ) * Complex.I) := calc
        w₀ * Complex.exp (θ * Complex.I)
            = Complex.exp (w₀.arg * Complex.I) * Complex.exp (θ * Complex.I) := by rw [hw₀_exp]
        _ = Complex.exp ((θ + w₀.arg : ℝ) * Complex.I) := by
          rw [← Complex.exp_add, Complex.ofReal_add, add_mul]; congr 1; ring
      simp only [u₁, hw]
    exact heq ▸ hLlt
  have hderiv₁ : deriv f₁ 0 ≠ 0 → deriv f 0 ≠ 0 := by
    intro hne h0
    have hfd : DifferentiableAt ℂ f (w₀ * 0) := by
      rw [mul_zero]
      exact hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hmul : HasDerivAt (fun z : ℂ => w₀ * z) w₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul w₀
    have hd := hfd.hasDerivAt.comp 0 hmul
    rw [show (f ∘ fun z => w₀ * z) = f₁ from rfl] at hd
    rw [hd.deriv, mul_zero, h0, zero_mul] at hne
    exact hne rfl
  refine hderiv₁ ?_
  let S_pos : Set ℂ := {z ∈ sphere (0 : ℂ) 1 | c₀ < u₁ z}
  let S_neg : Set ℂ := {z ∈ sphere (0 : ℂ) 1 | u₁ z < c₀}
  have hf_neg : DifferentiableOn ℂ (-f₁) (ball (0 : ℂ) 1) := hf₁.neg
  have hu_neg_cont : ContinuousOn (-u₁) (closedBall (0 : ℂ) 1) := hu₁_cont.neg
  have hu_neg_re : ∀ z ∈ ball (0 : ℂ) 1, (-u₁) z = ((-f₁) z).re := fun z hz => by
    simp [hu₁_re z hz]
  have hu_neg_uni : IsUnimodalOn (-u₁) (sphere (0 : ℂ) 1) := isUnimodalOn_neg_sphere hu₁_uni
  have hu_neg_1 : (-u₁) 1 = -c₀ := by simp [hu₁_1]
  have hLgt_neg : circleLengthGt (-u₁) (-c₀) ≤ Real.pi := by
    have heq : circleLengthGt (-u₁) (-c₀) = circleLengthLt u₁ c₀ := by
      simp [circleLengthGt, circleLengthLt]
    exact heq ▸ hLlt₁
  have hLlt_neg : circleLengthLt (-u₁) (-c₀) ≤ Real.pi := by
    have heq : circleLengthLt (-u₁) (-c₀) = circleLengthGt u₁ c₀ := by
      simp [circleLengthGt, circleLengthLt]
    exact heq ▸ hLgt₁
  by_cases hSpe : S_pos.Nonempty
  · by_cases hSne : S_neg.Nonempty
    · obtain ⟨α₁, β₁, h0₁, h1, h2π₁, hA1⟩ := open_preimage_Ioo_of_sphere hu₁_sph hu₁_uni hu₁_1 hSpe
      have hSpos_neg : ({z ∈ sphere (0 : ℂ) 1 | -c₀ < (-u₁) z}).Nonempty := by
        simpa [S_neg] using hSne
      obtain ⟨α₂, β₂, h0₂, h2, h2π₂, hA2_raw⟩ :=
        open_preimage_Ioo_of_sphere hu₁_sph.neg hu_neg_uni hu_neg_1 hSpos_neg
      have hA2 : {θ ∈ Ioo 0 (2 * Real.pi) | u₁ (Complex.exp (θ * Complex.I)) < c₀} = Ioo α₂ β₂ := by
        simpa using hA2_raw
      have hdisj : β₁ ≤ α₂ ∨ β₂ ≤ α₁ := by
        by_contra hnot
        push Not at hnot
        have hlt : max α₁ α₂ < min β₁ β₂ := max_lt (lt_min h1 hnot.2) (lt_min hnot.1 h2)
        have hm1_l : α₁ ≤ max α₁ α₂ := le_max_left _ _
        have hm2_l : α₂ ≤ max α₁ α₂ := le_max_right _ _
        have hm1_r : min β₁ β₂ ≤ β₁ := min_le_left _ _
        have hm2_r : min β₁ β₂ ≤ β₂ := min_le_right _ _
        let m : ℝ := (max α₁ α₂ + min β₁ β₂) / 2
        have hm_lo : max α₁ α₂ < m := (lt_div_iff₀ two_pos).2 (by linarith [hlt])
        have hm_hi : m < min β₁ β₂ := (div_lt_iff₀ two_pos).2 (by linarith [hlt])
        have hm1 : m ∈ Ioo α₁ β₁ := ⟨lt_of_le_of_lt hm1_l hm_lo, lt_of_lt_of_le hm_hi hm1_r⟩
        have hm2 : m ∈ Ioo α₂ β₂ := ⟨lt_of_le_of_lt hm2_l hm_lo, lt_of_lt_of_le hm_hi hm2_r⟩
        have hmA1 : m ∈ {θ ∈ Ioo 0 (2 * Real.pi) | c₀ < u₁ (Complex.exp (θ * Complex.I))} := by
          rw [hA1]; exact hm1
        have hmA2 : m ∈ {θ ∈ Ioo 0 (2 * Real.pi) | u₁ (Complex.exp (θ * Complex.I)) < c₀} := by
          rw [hA2]; exact hm2
        exact lt_irrefl c₀ (hmA1.2.trans hmA2.2)
      rcases hdisj with h12 | h21
      · exact deriv_zero_ne_zero_of_normalized hf₁ hu₁_cont hu₁_re hu₁_uni hu₁_1 hLgt₁ hLlt₁ hSpe
          (Or.inr ⟨α₁, β₁, α₂, β₂, h0₁, h1, h12, h2, h2π₂, hA1, hA2⟩)
      · have hne_neg : deriv (-f₁) 0 ≠ 0 := deriv_zero_ne_zero_of_normalized hf_neg hu_neg_cont
          hu_neg_re hu_neg_uni hu_neg_1 hLgt_neg hLlt_neg hSpos_neg
          (Or.inr ⟨α₂, β₂, α₁, β₁, h0₂, h2, h21, h1, h2π₁, hA2_raw, by simpa using hA1⟩)
        intro h0; exact hne_neg (by simp [h0])
    · exact deriv_zero_ne_zero_of_normalized hf₁ hu₁_cont hu₁_re hu₁_uni hu₁_1 hLgt₁ hLlt₁ hSpe
        (Or.inl (Set.not_nonempty_iff_eq_empty.1 hSne))
  · have hSne : S_neg.Nonempty := by
      rcases hu₁_uni.1 with ⟨p, hp, q, hq, hpq⟩
      by_contra hSne_no
      have hSpos_empty : S_pos = ∅ := Set.not_nonempty_iff_eq_empty.1 hSpe
      have hSneg_empty : S_neg = ∅ := Set.not_nonempty_iff_eq_empty.1 hSne_no
      have heq_const (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : u₁ z = c₀ := by
        apply le_antisymm
        · by_contra hgt
          have : z ∈ S_pos := ⟨hz, lt_of_not_ge hgt⟩
          rw [hSpos_empty] at this; exact this
        · by_contra hlt
          have : z ∈ S_neg := ⟨hz, lt_of_not_ge hlt⟩
          rw [hSneg_empty] at this; exact this
      exact hpq ((heq_const p hp).trans (heq_const q hq).symm)
    have hSpos_neg : ({z ∈ sphere (0 : ℂ) 1 | -c₀ < (-u₁) z}).Nonempty := by
      simpa [S_neg] using hSne
    have hSneg_neg : {z ∈ sphere (0 : ℂ) 1 | (-u₁) z < -c₀} = ∅ := by
      simpa [S_pos] using Set.not_nonempty_iff_eq_empty.1 hSpe
    have hne_neg : deriv (-f₁) 0 ≠ 0 := deriv_zero_ne_zero_of_normalized hf_neg hu_neg_cont
      hu_neg_re hu_neg_uni hu_neg_1 hLgt_neg hLlt_neg hSpos_neg (Or.inl hSneg_neg)
    intro h0; exact hne_neg (by simp [h0])

lemma mobius_denom_ne_zero {z₀ ζ : ℂ} (hz₀ : ‖z₀‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    1 + starRingEnd ℂ z₀ * ζ ≠ 0 := by
  intro h
  have h1 : ‖starRingEnd ℂ z₀ * ζ‖ = ‖-(1 : ℂ)‖ := by rw [← eq_neg_of_add_eq_zero_right h]
  rw [norm_neg, norm_one, norm_mul, Complex.norm_conj] at h1
  have : ‖z₀‖ * ‖ζ‖ ≤ ‖z₀‖ * 1 := mul_le_mul_of_nonneg_left hζ (norm_nonneg z₀)
  linarith

lemma mobius_normSq_diff (z₀ ζ : ℂ) :
    Complex.normSq (1 + starRingEnd ℂ z₀ * ζ) - Complex.normSq (ζ + z₀) =
      (1 - Complex.normSq z₀) * (1 - Complex.normSq ζ) := by
  have h1 : ((1 + starRingEnd ℂ z₀ * ζ) * starRingEnd ℂ (1 + starRingEnd ℂ z₀ * ζ) -
      (ζ + z₀) * starRingEnd ℂ (ζ + z₀)) =
      (1 - z₀ * starRingEnd ℂ z₀) * (1 - ζ * starRingEnd ℂ ζ) := by
    simp only [map_add, map_mul, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  simp only [Complex.mul_conj] at h1
  have hre := congrArg Complex.re h1
  simpa using hre

/-- The Möbius automorphism of the disc sending `-z₀` to `0`. -/
def mobiusMap (z₀ ζ : ℂ) : ℂ :=
  (ζ + z₀) / (1 + starRingEnd ℂ z₀ * ζ)

lemma mobiusMap_denom_ne_zero {z₀ ζ : ℂ} (hz₀ : ‖z₀‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    1 + starRingEnd ℂ z₀ * ζ ≠ 0 :=
  mobius_denom_ne_zero hz₀ hζ

lemma mobiusMap_mem_closedBall {z₀ ζ : ℂ} (hz₀ : ‖z₀‖ < 1) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    mobiusMap z₀ ζ ∈ closedBall (0 : ℂ) 1 := by
  have hz₀_nsq : Complex.normSq z₀ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z₀]
  have hζ_norm : ‖ζ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hζ
  have hζ_nsq : Complex.normSq ζ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
  have hdiff := mobius_normSq_diff z₀ ζ
  have hnn : 0 ≤ (1 - Complex.normSq z₀) * (1 - Complex.normSq ζ) :=
    mul_nonneg (sub_nonneg.2 hz₀_nsq.le) (sub_nonneg.2 hζ_nsq)
  have hden_pos : 0 < Complex.normSq (1 + starRingEnd ℂ z₀ * ζ) :=
    Complex.normSq_pos.2 (mobiusMap_denom_ne_zero hz₀ hζ_norm)
  rw [mem_closedBall, dist_zero_right]
  have hsq : ‖mobiusMap z₀ ζ‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    dsimp only [mobiusMap]
    rw [map_div₀]
    exact (div_le_one hden_pos).2 (by linarith)
  nlinarith [norm_nonneg (mobiusMap z₀ ζ)]

lemma mobiusMap_mem_ball {z₀ ζ : ℂ} (hz₀ : ‖z₀‖ < 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    mobiusMap z₀ ζ ∈ ball (0 : ℂ) 1 := by
  have hz₀_nsq : Complex.normSq z₀ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z₀]
  have hζ_norm : ‖ζ‖ < 1 := by simpa [mem_ball, dist_zero_right] using hζ
  have hζ_nsq : Complex.normSq ζ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
  have hdiff := mobius_normSq_diff z₀ ζ
  have hpos : 0 < (1 - Complex.normSq z₀) * (1 - Complex.normSq ζ) :=
    mul_pos (sub_pos.2 hz₀_nsq) (sub_pos.2 hζ_nsq)
  have hden_pos : 0 < Complex.normSq (1 + starRingEnd ℂ z₀ * ζ) :=
    Complex.normSq_pos.2 (mobiusMap_denom_ne_zero hz₀ hζ_norm.le)
  rw [mem_ball, dist_zero_right]
  have hsq : ‖mobiusMap z₀ ζ‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    dsimp only [mobiusMap]
    rw [map_div₀]
    exact (div_lt_one hden_pos).2 (by linarith)
  nlinarith [norm_nonneg (mobiusMap z₀ ζ)]

lemma mobiusMap_mem_sphere {z₀ ζ : ℂ} (hz₀ : ‖z₀‖ < 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    mobiusMap z₀ ζ ∈ sphere (0 : ℂ) 1 := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
  have hζ_nsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
  have hdiff := mobius_normSq_diff z₀ ζ
  rw [hζ_nsq, sub_self, mul_zero, sub_eq_zero] at hdiff
  have hden_pos : 0 < Complex.normSq (1 + starRingEnd ℂ z₀ * ζ) :=
    Complex.normSq_pos.2 (mobiusMap_denom_ne_zero hz₀ hζ_norm.le)
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖mobiusMap z₀ ζ‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    dsimp only [mobiusMap]
    rw [map_div₀, ← hdiff, div_self hden_pos.ne']
  nlinarith [norm_nonneg (mobiusMap z₀ ζ)]

lemma mobiusMap_neg_comp {z₀ ζ : ℂ} (hz₀ : ‖z₀‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    mobiusMap (-z₀) (mobiusMap z₀ ζ) = ζ := by
  have hz₀_nsq : Complex.normSq z₀ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z₀]
  have hd1 : 1 + starRingEnd ℂ z₀ * ζ ≠ 0 := mobiusMap_denom_ne_zero hz₀ hζ
  have h1nz : 1 - z₀ * starRingEnd ℂ z₀ ≠ 0 := by
    have heq : 1 - z₀ * starRingEnd ℂ z₀ = ((1 - Complex.normSq z₀ : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.ofReal_sub, Complex.ofReal_one]
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.2 hz₀_nsq).ne'
  have hm_mul : mobiusMap z₀ ζ * (1 + starRingEnd ℂ z₀ * ζ) = ζ + z₀ := div_mul_cancel₀ _ hd1
  have hnum : mobiusMap z₀ ζ + (-z₀) =
      ((1 - z₀ * starRingEnd ℂ z₀) * ζ) / (1 + starRingEnd ℂ z₀ * ζ) := by
    refine eq_div_of_mul_eq hd1 ?_
    rw [add_mul, hm_mul]; ring
  have hden : 1 + starRingEnd ℂ (-z₀) * mobiusMap z₀ ζ =
      (1 - z₀ * starRingEnd ℂ z₀) / (1 + starRingEnd ℂ z₀ * ζ) := by
    refine eq_div_of_mul_eq hd1 ?_
    rw [map_neg, add_mul, neg_mul, neg_mul, mul_assoc, hm_mul]; ring
  change (mobiusMap z₀ ζ + -z₀) / (1 + starRingEnd ℂ (-z₀) * mobiusMap z₀ ζ) = ζ
  rw [hnum, hden, div_div_div_cancel_right₀ hd1, mul_comm _ ζ, mul_div_assoc, div_self h1nz,
    mul_one]

/-- **Nonvanishing derivative on the unit disk**: if `f` is holomorphic on `ball 0 1` and its real
part `u` extends continuously to `closedBall 0 1` as a unimodal function on `sphere 0 1`, then
`deriv f z₀ ≠ 0` for every `z₀ ∈ ball 0 1`. -/
theorem holomorphic_unimodal_deriv_ne_zero {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1))
    (hu_re : ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re)
    (hu_uni : IsUnimodalOn u (sphere (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    deriv f z₀ ≠ 0 := by
  have hz₀_norm : ‖z₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz₀
  have hneg_norm : ‖-z₀‖ < 1 := by rwa [norm_neg]
  let T : ℂ → ℂ := mobiusMap z₀
  let Tinv : ℂ → ℂ := mobiusMap (-z₀)
  let sphHomeo : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun ζ => ⟨T ζ.1, mobiusMap_mem_sphere hz₀_norm ζ.2⟩
      invFun := fun w => ⟨Tinv w.1, mobiusMap_mem_sphere hneg_norm w.2⟩
      left_inv := fun ζ => Subtype.ext <|
        mobiusMap_neg_comp hz₀_norm (mem_sphere_zero_iff_norm.1 ζ.2).le
      right_inv := fun w => Subtype.ext <| by
        simpa [T, Tinv, neg_neg] using
          mobiusMap_neg_comp hneg_norm (mem_sphere_zero_iff_norm.1 w.2).le
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.add continuous_const).div
          (continuous_const.add (continuous_const.mul continuous_subtype_val))
          fun ζ => mobiusMap_denom_ne_zero hz₀_norm (mem_sphere_zero_iff_norm.1 ζ.2).le) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtype_val.add continuous_const).div
          (continuous_const.add (continuous_const.mul continuous_subtype_val))
          fun w => mobiusMap_denom_ne_zero hneg_norm (mem_sphere_zero_iff_norm.1 w.2).le) _ }
  have hT_diff : DifferentiableOn ℂ T (ball (0 : ℂ) 1) := fun ζ hζ =>
    (((differentiableAt_id.add_const z₀).div
      ((differentiableAt_id.const_mul (starRingEnd ℂ z₀)).const_add 1)
      (mobiusMap_denom_ne_zero hz₀_norm
        (le_of_lt (by simpa [mem_ball, dist_zero_right] using hζ))))).differentiableWithinAt
  have hT_cont : ContinuousOn T (closedBall (0 : ℂ) 1) :=
    (continuousOn_id.add continuousOn_const).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun ζ hζ => mobiusMap_denom_ne_zero hz₀_norm
        (by simpa [mem_closedBall, dist_zero_right] using hζ)
  have h0_ne : deriv (f ∘ T) 0 ≠ 0 := holomorphic_unimodal_deriv_zero_ne_zero
    (hf.comp hT_diff fun ζ hζ => mobiusMap_mem_ball hz₀_norm hζ)
    (hu_cont.comp hT_cont fun ζ hζ => mobiusMap_mem_closedBall hz₀_norm hζ)
    (fun ζ hζ => hu_re (T ζ) (mobiusMap_mem_ball hz₀_norm hζ))
    (hu_uni.comp_homeomorph sphHomeo fun _ => rfl)
  have hT0 : T 0 = z₀ := by simp [T, mobiusMap]
  have hT_deriv0 : HasDerivAt T (1 - z₀ * starRingEnd ℂ z₀) 0 := by
    have hnum : HasDerivAt (fun ζ : ℂ => ζ + z₀) 1 0 := (hasDerivAt_id 0).add_const z₀
    have hden : HasDerivAt (fun ζ : ℂ => 1 + starRingEnd ℂ z₀ * ζ) (starRingEnd ℂ z₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ z₀)).const_add 1
    have hq := hnum.div hden (by simp)
    rw [show ((fun ζ : ℂ => ζ + z₀) / fun ζ : ℂ => 1 + starRingEnd ℂ z₀ * ζ) = T from rfl] at hq
    convert hq using 1
    ring
  have hf_at : DifferentiableAt ℂ f z₀ := hf.differentiableAt (isOpen_ball.mem_nhds hz₀)
  have hcomp := (hT0 ▸ hf_at.hasDerivAt).comp 0 hT_deriv0
  rw [hT0] at hcomp
  rw [hcomp.deriv] at h0_ne
  exact left_ne_zero_of_mul h0_ne

end PDEBase.Elliptic

end
