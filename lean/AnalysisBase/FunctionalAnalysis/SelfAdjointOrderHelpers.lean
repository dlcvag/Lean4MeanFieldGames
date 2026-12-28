/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.PositiveOperators

/-!
# Order and projection helpers for spectral families

Elementary facts about the Loewner order on bounded self-adjoint operators on a Hilbert space `H`
over `𝕜` (`ℝ` or `ℂ`), used to build spectral families (Friedman, *Foundations of Modern
Analysis*, §6.6, pp. 224–225): positivity criteria, the Loewner order via quadratic forms,
Problem 6.6.4 (`norm_le_of_selfAdjoint_bounds`), and the order on orthogonal projections.
Split from `AnalysisBase.FunctionalAnalysis.SpectralFamily`.
-/

open scoped InnerProductSpace Topology
open Filter Set

namespace AnalysisBase.FunctionalAnalysis

section Helpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Helper: `RCLike.ofReal r • 1` is self-adjoint for every `r : ℝ`. -/
lemma isSelfAdjoint_ofReal_smul_one (r : ℝ) :
    IsSelfAdjoint ((r : 𝕜) • (1 : H →L[𝕜] H)) := by
  rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]

/-- Helper: for a self-adjoint operator `S`, `RCLike.re ⟪(S ^ 2) x, x⟫_𝕜 = ‖S x‖ ^ 2`. -/
lemma re_inner_sq_self {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (x : H) :
    RCLike.re ⟪(S ^ 2) x, x⟫_𝕜 = ‖S x‖ ^ 2 := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) (S x) x
  simp only [ContinuousLinearMap.coe_coe] at hsym
  rw [sq, ContinuousLinearMap.mul_apply, hsym, inner_self_eq_norm_sq]

/-- Helper: for a self-adjoint operator `S`, `⟪S x, y⟫_𝕜 = ⟪x, S y⟫_𝕜`. -/
lemma inner_selfAdjoint_left {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (x y : H) :
    ⟪S x, y⟫_𝕜 = ⟪x, S y⟫_𝕜 := by
  simpa only [ContinuousLinearMap.coe_coe] using
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) x y

/-- Helper: `S ≤ T` in the Loewner order implies `RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜`. -/
lemma re_inner_le_of_le {S T : H →L[𝕜] H} (h : S ≤ T) (x : H) :
    RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  have hpos : (T - S).IsPositive := ContinuousLinearMap.le_def.mp h
  have hnn := hpos.re_inner_nonneg_left x
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub] at hnn
  linarith

/-- Helper: construct `IsPositive` from `IsSelfAdjoint` and `∀ x, 0 ≤ re ⟪T x, x⟫`. -/
lemma isPositive_of_isSelfAdjoint {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    (hnn : ∀ x : H, 0 ≤ RCLike.re ⟪T x, x⟫_𝕜) : T.IsPositive :=
  ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT, hnn⟩

/-- Helper: a nonnegative real scalar multiple of a positive operator is positive. -/
lemma isPositive_ofReal_smul {r : ℝ} (hr : 0 ≤ r) {T : H →L[𝕜] H} (hT : T.IsPositive) :
    ((r : 𝕜) • T).IsPositive := by
  refine isPositive_of_isSelfAdjoint ?_ fun x => ?_
  · rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, hT.isSelfAdjoint.star_eq]
  · rw [ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    exact mul_nonneg hr (hT.re_inner_nonneg_left x)

/-- Helper: the square of a self-adjoint operator is positive. -/
lemma isPositive_sq_of_isSelfAdjoint' {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) :
    (S ^ 2).IsPositive :=
  isPositive_of_isSelfAdjoint (hS.pow 2) fun x => by
    rw [re_inner_sq_self hS x]; exact sq_nonneg _

/-- Helper: for self-adjoint `S` and `T`, `S ≤ T` iff `∀ x, re ⟪S x, x⟫ ≤ re ⟪T x, x⟫`. -/
lemma le_iff_re_inner_le {S T : H →L[𝕜] H} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    S ≤ T ↔ ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  refine ⟨fun h x => re_inner_le_of_le h x, fun h => ?_⟩
  rw [ContinuousLinearMap.le_def]
  refine isPositive_of_isSelfAdjoint (hT.sub hS) fun x => ?_
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub]
  linarith [h x]

/-- Helper: `RCLike.re ⟪((r : 𝕜) • (1 : H →L[𝕜] H)) x, x⟫_𝕜 = r * ‖x‖ ^ 2`. -/
lemma re_inner_ofReal_smul_one (r : ℝ) (x : H) :
    RCLike.re ⟪((r : 𝕜) • (1 : H →L[𝕜] H)) x, x⟫_𝕜 = r * ‖x‖ ^ 2 := by
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

/-- Friedman, Problem 6.6.4 (p. 225): if `T` is a bounded self-adjoint operator on a Hilbert space
`H` over `𝕜` (`ℝ` or `ℂ`) and `-η • 1 ≤ T ≤ η • 1` for some `η ≥ 0`, then `‖T‖ ≤ η`. -/
theorem norm_le_of_selfAdjoint_bounds {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) {η : ℝ}
    (hη : 0 ≤ η) (hlo : -((η : 𝕜) • (1 : H →L[𝕜] H)) ≤ T)
    (hhi : T ≤ (η : 𝕜) • (1 : H →L[𝕜] H)) : ‖T‖ ≤ η := by
  have hbound : ∀ x : H, |RCLike.re ⟪T x, x⟫_𝕜| ≤ η * ‖x‖ ^ 2 := by
    intro x
    have h1 := re_inner_le_of_le hhi x
    have h2 := re_inner_le_of_le hlo x
    rw [re_inner_ofReal_smul_one] at h1
    rw [ContinuousLinearMap.neg_apply, inner_neg_left, map_neg, re_inner_ofReal_smul_one] at h2
    exact abs_le.mpr ⟨h2, h1⟩
  refine ContinuousLinearMap.opNorm_le_bound T hη fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    exact mul_nonneg hη (norm_nonneg x)
  by_cases hx : x = 0
  · simp [hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  let u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  let v : H := ((‖T x‖⁻¹ : ℝ) : 𝕜) • (T x)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, abs_of_pos (inv_pos.mpr hTx_pos), inv_mul_cancel₀ hTx_pos.ne']
  -- Polarization identity: `4 * re ⟪T u, v⟫ = re ⟪T (u + v), u + v⟫ - re ⟪T (u - v), u - v⟫`.
  have hpol : 4 * RCLike.re ⟪T u, v⟫_𝕜 =
      RCLike.re ⟪T (u + v), u + v⟫_𝕜 - RCLike.re ⟪T (u - v), u - v⟫_𝕜 := by
    have hsym_uv : RCLike.re ⟪T v, u⟫_𝕜 = RCLike.re ⟪T u, v⟫_𝕜 := by
      rw [inner_selfAdjoint_left hT v u, inner_re_symm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hsym_uv]
    ring
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := parallelogram_law_with_norm 𝕜 u v
    rw [sq, sq, sq, sq]
    linarith
  have h4 : 4 * RCLike.re ⟪T u, v⟫_𝕜 ≤ 4 * η := by
    have h1 := (abs_le.mp (hbound (u + v))).2
    have h2 := (abs_le.mp (hbound (u - v))).1
    rw [hu, hv] at hpar
    rw [hpol]
    linarith [mul_le_mul_of_nonneg_left (le_of_eq hpar) hη]
  have huv_eq : RCLike.re ⟪T u, v⟫_𝕜 = ‖T x‖ / ‖x‖ := by
    dsimp only [u, v]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    field_simp [hx_pos.ne', hTx_pos.ne']
  rw [huv_eq] at h4
  exact (div_le_iff₀ hx_pos).mp (by linarith)

/-- An orthogonal projection `P` (`IsStarProjection P`) is positive and satisfies `0 ≤ P ≤ 1`. -/
lemma isPositive_of_isStarProjection {P : H →L[𝕜] H} (hP : IsStarProjection P) :
    P.IsPositive := by
  refine isPositive_of_isSelfAdjoint hP.isSelfAdjoint fun x => ?_
  have hsq : P ^ 2 = P := by rw [sq, hP.isIdempotentElem.eq]
  rw [← hsq, re_inner_sq_self hP.isSelfAdjoint x]
  exact sq_nonneg _

/-- For an orthogonal projection `P`, `1 - P` is also an orthogonal projection. -/
lemma isStarProjection_one_sub {P : H →L[𝕜] H} (hP : IsStarProjection P) :
    IsStarProjection (1 - P) := by
  refine ⟨?_, (IsSelfAdjoint.one (H →L[𝕜] H)).sub hP.isSelfAdjoint⟩
  rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hP.isIdempotentElem.eq]
  abel

/-- For orthogonal projections `P` and `Q`, `P ≤ Q` implies `Q * P = P` and `P * Q = P`. -/
lemma mul_eq_of_isStarProjection_le {P Q : H →L[𝕜] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hle : P ≤ Q) : Q * P = P ∧ P * Q = P := by
  have hQP : Q * P = P := by
    ext x
    have h1Q : IsStarProjection (1 - Q) := isStarProjection_one_sub hQ
    have h1P : IsStarProjection (1 - P) := isStarProjection_one_sub hP
    have hle' : 1 - Q ≤ 1 - P := by
      rw [ContinuousLinearMap.le_def]
      have : (1 - P) - (1 - Q) = Q - P := by abel
      rw [this]
      exact ContinuousLinearMap.le_def.mp hle
    have hnorm : ‖(1 - Q) (P x)‖ ^ 2 ≤ 0 := by
      have hsq1 : ‖(1 - Q) (P x)‖ ^ 2 = RCLike.re ⟪(1 - Q) (P x), P x⟫_𝕜 := by
        rw [← re_inner_sq_self h1Q.isSelfAdjoint (P x), sq, h1Q.isIdempotentElem.eq]
      have hsq2 : RCLike.re ⟪(1 - P) (P x), P x⟫_𝕜 = 0 := by
        have h0 : (1 - P) (P x) = 0 := by
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
            ← ContinuousLinearMap.mul_apply, hP.isIdempotentElem.eq, sub_self]
        rw [h0, inner_zero_left, map_zero]
      rw [hsq1]
      exact (re_inner_le_of_le hle' (P x)).trans_eq hsq2
    have hzero : (1 - Q) (P x) = 0 := by
      have : ‖(1 - Q) (P x)‖ = 0 := by nlinarith [norm_nonneg ((1 - Q) (P x))]
      exact norm_eq_zero.mp this
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at hzero
    exact hzero.symm
  have hPQ : P * Q = P := by
    have := congrArg star hQP
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using this
  exact ⟨hQP, hPQ⟩

/-- For orthogonal projections `P` and `Q`, if `Q * P = P` then `P ≤ Q`. -/
lemma isStarProjection_le_of_mul_eq {P Q : H →L[𝕜] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hQP : Q * P = P) : P ≤ Q := by
  have hPQ : P * Q = P := by
    have := congrArg star hQP
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using this
  have hsub : IsStarProjection (Q - P) := by
    refine ⟨?_, hQ.isSelfAdjoint.sub hP.isSelfAdjoint⟩
    rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hQ.isIdempotentElem.eq,
      hP.isIdempotentElem.eq, hQP, hPQ]
    abel
  rw [ContinuousLinearMap.le_def]
  exact isPositive_of_isStarProjection hsub

end Helpers

end AnalysisBase.FunctionalAnalysis
