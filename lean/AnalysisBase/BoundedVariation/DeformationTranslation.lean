/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationBasic
import AnalysisBase.BoundedVariation.DeformationCutoff
import AnalysisBase.BoundedVariation.DeformationDuality
import AnalysisBase.BoundedVariation.DeformationTensor

/-! # The translation estimate from tensor representations

Step 3 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, abstract part. Let `v` be an
integrable field vanishing outside `closedBall 0 R` with `|ε(v)|(ℝ^d) < ∞`.

* `pairing_le_of_tensor`: a smooth symmetric tensor `T` with Frobenius norm at most `c` on
  `closedBall 0 (R + 2)` pairs with `v` by at most `c |ε(v)|(ℝ^d)`: `∫ ∑ᵢⱼ vᵢ ∂ⱼTᵢⱼ ≤ c |ε(v)|`.
  The tensor is cut off by a smooth bump equal to `1` on `closedBall 0 (R + 1)`.
* `translation_le_of_tensors`: if for every smooth unit-bounded test field `ψ` supported in
  `closedBall 0 (R + 2)` the translation difference `ψ(· - h) - ψ` is the row divergence of a smooth
  symmetric tensor of Frobenius norm at most `c` on `closedBall 0 (R + 2)`, then
  `∫ ‖v(· + h) - v‖ ≤ c |ε(v)|(ℝ^d)`. This uses the duality `exists_smooth_dual`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The pairing of `v` with a smooth symmetric tensor `T` of Frobenius norm at most `c` on
`closedBall 0 (R + 2)` is at most `c |ε(v)|(ℝ^d)`, for `v` vanishing outside `closedBall 0 R`.
Here `c > 0`. -/
theorem pairing_le_of_tensor_pos {v : E d → E d} {R : ℝ} (hR : 0 ≤ R)
    (hv0 : ∀ x, R < ‖x‖ → v x = 0) (hV : deformationVariation (univ : Set (E d)) v < ⊤)
    {T : Fin d → Fin d → E d → ℝ} (hT : ∀ i j, ContDiff ℝ ∞ (T i j))
    (hsymm : ∀ i j, T i j = T j i) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ closedBall (0 : E d) (R + 2), ∑ i, ∑ j, T i j x ^ 2 ≤ c ^ 2) :
    ∫ x, ∑ i, ∑ j, v x i * coordDeriv (T i j) j x ≤
      c * (deformationVariation (univ : Set (E d)) v).toReal := by
  let χ : ContDiffBump (0 : E d) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ1 : ContDiff ℝ 1 (χ : E d → ℝ) := χ.contDiff
  have hTc : ∀ i j, ContDiff ℝ 1 (fun x => c⁻¹ * T i j x) := fun i j =>
    contDiff_const.mul ((hT i j).of_le (by simp))
  let Ψ : SymUnitTensorField d (univ : Set (E d)) :=
    { val := fun i j x => χ x * (c⁻¹ * T i j x)
      smooth := fun i j => χ.contDiff.mul (contDiff_const.mul (hT i j))
      compact := fun i j => χ.hasCompactSupport.mul_right
      inside := fun i j => subset_univ _
      symm := fun i j => by funext x; simp [hsymm i j]
      bound := fun x => by
        by_cases hx : x ∈ closedBall (0 : E d) (R + 2)
        · have h1 : χ x ^ 2 ≤ 1 := by nlinarith [χ.nonneg (x := x), χ.le_one (x := x)]
          have h2 : ∀ i j, (χ x * (c⁻¹ * T i j x)) ^ 2 = χ x ^ 2 * (c⁻¹ ^ 2 * T i j x ^ 2) :=
            fun i j => by ring
          simp_rw [h2]
          simp only [← Finset.mul_sum]
          have h3 : c⁻¹ ^ 2 * ∑ i, ∑ j, T i j x ^ 2 ≤ 1 := by
            have := mul_le_mul_of_nonneg_left (hb x hx) (sq_nonneg c⁻¹)
            rwa [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow] at this
          have h4 : 0 ≤ c⁻¹ ^ 2 * ∑ i, ∑ j, T i j x ^ 2 :=
            mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
              Finset.sum_nonneg fun j _ => sq_nonneg _)
          calc χ x ^ 2 * (c⁻¹ ^ 2 * ∑ i, ∑ j, T i j x ^ 2) ≤ 1 * 1 :=
                mul_le_mul h1 h3 h4 zero_le_one
            _ = 1 := one_mul 1
        · have : χ x = 0 := by
            by_contra hne
            exact hx (by
              have := (χ.support_eq ▸ (Function.mem_support.2 hne) : x ∈ ball (0 : E d) (R + 2))
              exact ball_subset_closedBall this)
          simp [this] }
  -- the pairing with `Ψ` is at most the total deformation
  have hle : ENNReal.ofReal (∫ x in (univ : Set (E d)),
      ∑ i, ∑ j, v x i * coordDeriv (Ψ.val i j) j x) ≤
      deformationVariation (univ : Set (E d)) v :=
    le_iSup (fun Φ : SymUnitTensorField d (univ : Set (E d)) =>
      ENNReal.ofReal (∫ x in (univ : Set (E d)),
        ∑ i, ∑ j, v x i * coordDeriv (Φ.val i j) j x)) Ψ
  have hle' := (ENNReal.ofReal_le_iff_le_toReal hV.ne).1 hle
  -- identify the pairing with `c⁻¹` times the pairing with `T`
  have hpt : ∀ x, ∑ i, ∑ j, v x i * coordDeriv (Ψ.val i j) j x =
      c⁻¹ * ∑ i, ∑ j, v x i * coordDeriv (T i j) j x := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · have hxb : x ∈ ball (0 : E d) χ.rIn := by
        simp only [mem_ball_zero_iff]; change ‖x‖ < R + 1; linarith
      have hχx : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hxb)
      have hχd : ∀ j, coordDeriv (χ : E d → ℝ) j x = 0 := fun j => by
        unfold coordDeriv
        rw [(χ.eventuallyEq_one_of_mem_ball hxb).fderiv_eq]
        simp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := coordDeriv_cutoff_mul hχ1 (hTc i j) j x
      simp only [Ψ]
      rw [this, hχd, hχx, coordDeriv_const_mul _ (((hT i j).differentiable (by simp)) x)]
      ring
    · have : v x = 0 := hv0 x (not_le.1 hx)
      simp [this]
  rw [Measure.restrict_univ] at hle'
  simp_rw [hpt, integral_const_mul] at hle'
  have := mul_le_mul_of_nonneg_left hle' hc.le
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  exact this

/-- The pairing of `v` with a smooth symmetric tensor `T` of Frobenius norm at most `c ≥ 0` on
`closedBall 0 (R + 2)` is at most `c |ε(v)|(ℝ^d)`, for `v` vanishing outside `closedBall 0 R`. -/
theorem pairing_le_of_tensor {v : E d → E d} {R : ℝ} (hR : 0 ≤ R)
    (hv0 : ∀ x, R < ‖x‖ → v x = 0) (hV : deformationVariation (univ : Set (E d)) v < ⊤)
    {T : Fin d → Fin d → E d → ℝ} (hT : ∀ i j, ContDiff ℝ ∞ (T i j))
    (hsymm : ∀ i j, T i j = T j i) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x ∈ closedBall (0 : E d) (R + 2), ∑ i, ∑ j, T i j x ^ 2 ≤ c ^ 2) :
    ∫ x, ∑ i, ∑ j, v x i * coordDeriv (T i j) j x ≤
      c * (deformationVariation (univ : Set (E d)) v).toReal := by
  set V := (deformationVariation (univ : Set (E d)) v).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < c + ε / (V + 1) := by positivity
  have := pairing_le_of_tensor_pos hR hv0 hV hT hsymm hpos (fun x hx => (hb x hx).trans (by
    have : c ≤ c + ε / (V + 1) := by
      have : 0 ≤ ε / (V + 1) := by positivity
      linarith
    exact pow_le_pow_left₀ hc this 2))
  refine this.trans ?_
  have h2 : ε / (V + 1) * V ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **The translation estimate from tensor representations.** Let `v` be integrable on `E d`,
vanishing outside `closedBall 0 R`, with finite total deformation, and let `‖h‖ ≤ 1`. Suppose every
smooth test field `ψ` with `|ψᵢ| ≤ 1` vanishing outside `closedBall 0 (R + 2)` has
`ψᵢ(· - h) - ψᵢ = ∑ⱼ ∂ⱼ Tᵢⱼ` for a smooth symmetric tensor `T` of Frobenius norm at most `c` on
`closedBall 0 (R + 2)`. Then `∫ ‖v(· + h) - v‖ ≤ c |ε(v)|(ℝ^d)`. -/
theorem translation_le_of_tensors {v : E d → E d} (hv : Integrable v) {R : ℝ} (hR : 0 ≤ R)
    (hv0 : ∀ x, R < ‖x‖ → v x = 0) (hV : deformationVariation (univ : Set (E d)) v < ⊤)
    {h : E d} (hh : ‖h‖ ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (htens : ∀ ψ : Fin d → E d → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) → (∀ i, HasCompactSupport (ψ i)) →
      (∀ i x, R + 2 < ‖x‖ → ψ i x = 0) → (∀ i x, |ψ i x| ≤ 1) →
      ∃ T : Fin d → Fin d → E d → ℝ, (∀ i j, ContDiff ℝ ∞ (T i j)) ∧ (∀ i j, T i j = T j i) ∧
        (∀ i x, ∑ j, coordDeriv (T i j) j x = ψ i (x - h) - ψ i x) ∧
        ∀ x ∈ closedBall (0 : E d) (R + 2), ∑ i, ∑ j, T i j x ^ 2 ≤ c ^ 2) :
    ∫ x, ‖v (x + h) - v x‖ ≤ c * (deformationVariation (univ : Set (E d)) v).toReal := by
  set w : E d → E d := fun x => v (x + h) - v x with hw
  have hvh : Integrable (fun x => v (x + h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable hv
  have hwi : Integrable w := hvh.sub hv
  have hw0 : ∀ x, R + 1 < ‖x‖ → w x = 0 := fun x hx => by
    have h1 : v x = 0 := hv0 x (by linarith)
    have h2 : v (x + h) = 0 := hv0 _ (by
      have := norm_sub_norm_le x (-h)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith)
    simp [hw, h1, h2]
  obtain ⟨ψ, hψd, hψc, hψ0, hψn, hlim⟩ := exists_smooth_dual hwi hw0
  refine le_of_tendsto' hlim fun n => ?_
  set ψ' : Fin d → E d → ℝ := fun i x => ψ n x i with hψ'
  have hψ'd : ∀ i, ContDiff ℝ ∞ (ψ' i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hψd n)
  have hψ'c : ∀ i, HasCompactSupport (ψ' i) := fun i =>
    (hψc n).comp_left (g := fun y : E d => y i) rfl
  have hψ'0 : ∀ i x, R + 2 < ‖x‖ → ψ' i x = 0 := fun i x hx => by
    simp [hψ', hψ0 n x (by linarith)]
  have hψ'n : ∀ i x, |ψ' i x| ≤ 1 := fun i x => by
    have := PiLp.norm_apply_le (ψ n x) i
    simp only [Real.norm_eq_abs] at this
    exact this.trans (hψn n x)
  obtain ⟨T, hT, hTs, hTd, hTb⟩ := htens ψ' hψ'd hψ'c hψ'0 hψ'n
  have hinner : ∀ x, ⟪w x, ψ n x⟫ = ∑ i, (v (x + h) i - v x i) * ψ' i x := fun x => by
    simp [hw, hψ', PiLp.inner_apply, mul_comm]
  -- integrability of the pieces
  have hint : ∀ (f : E d → E d), Integrable f → ∀ (g : E d → ℝ), Continuous g →
      (∀ x, |g x| ≤ 1) → ∀ i, Integrable (fun x => f x i * g x) := fun f hf g hg hb i => by
    have h1 : Integrable (fun x => f x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hf
    exact h1.mul_bdd hg.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hb x)
  have hψ'cont : ∀ i, Continuous (ψ' i) := fun i => (hψ'd i).continuous
  have hI1 : ∀ i, Integrable (fun x => v x i * ψ' i (x - h)) := fun i =>
    hint v hv (fun x => ψ' i (x - h)) ((hψ'cont i).comp (continuous_id.sub continuous_const))
      (fun x => hψ'n i _) i
  have hI2 : ∀ i, Integrable (fun x => v x i * ψ' i x) := fun i =>
    hint v hv (ψ' i) (hψ'cont i) (hψ'n i) i
  have hshift : ∫ x, ∑ i, v (x + h) i * ψ' i x = ∫ x, ∑ i, v x i * ψ' i (x - h) := by
    have := integral_add_right_eq_self (μ := volume) (fun y => ∑ i, v y i * ψ' i (y - h)) h
    rw [← this]
    simp only [add_sub_cancel_right]
  have hsplit : ∫ x, ⟪w x, ψ n x⟫ = ∫ x, ∑ i, v x i * (ψ' i (x - h) - ψ' i x) := by
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib]
    rw [integral_sub, hshift, ← integral_sub]
    · simp_rw [← Finset.sum_sub_distrib, mul_sub]
    · exact integrable_finsetSum _ fun i _ => hI1 i
    · exact integrable_finsetSum _ fun i _ => hI2 i
    · exact integrable_finsetSum _ fun i _ => by
        simpa using hint (fun x => v (x + h)) hvh (ψ' i) (hψ'cont i) (hψ'n i) i
    · exact integrable_finsetSum _ fun i _ => by
        simpa using hint v hv (ψ' i) (hψ'cont i) (hψ'n i) i
  rw [hsplit]
  have hpt : ∀ x, ∑ i, v x i * (ψ' i (x - h) - ψ' i x) =
      ∑ i, ∑ j, v x i * coordDeriv (T i j) j x := fun x =>
    Finset.sum_congr rfl fun i _ => by rw [← hTd i x, Finset.mul_sum]
  simp_rw [hpt]
  exact pairing_le_of_tensor hR hv0 hV hT hTs hc hTb

end AnalysisBase.BoundedVariation
