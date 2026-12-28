/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Positive operators on a Hilbert space

Following Friedman, *Foundations of Modern Analysis* (Dover 1982), Section 6.6 (pp. 221-223), for
bounded linear operators on a Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`, expressed via `RCLike 𝕜`):

* `exists_real_polynomial_tendsto_sum_sq`: every positive operator `A` admits a sequence of real
  polynomials `p n` such that `∑ n < N, (p n)(A)² x → A x` for every `x ∈ H` (Lemma 6.6.1).
* `isPositive_mul_of_commute`: if `A` and `B` are commuting positive operators, then `A * B` is
  positive (Corollary 6.6.2).
* `exists_isSelfAdjoint_tendsto_of_monotone_commute`: Vigier's theorem for a monotone-increasing
  sequence of pairwise commuting self-adjoint operators bounded above by a commuting self-adjoint
  operator `B`, giving strong convergence to a self-adjoint operator (Corollary 6.6.3).

Friedman states Chapter 6 for complex Hilbert spaces (noting real Hilbert spaces on p. 201), and
defines a positive operator as a bounded self-adjoint operator `A` satisfying `(A x, x) ≥ 0` for
all `x ∈ H`, with `A ≤ B` defined for self-adjoint `A`, `B` by `B - A ≥ 0`. For a complete inner
product space `H` over `𝕜` (`RCLike 𝕜`), this agrees with Mathlib's `ContinuousLinearMap.IsPositive`
(`IsSelfAdjoint A ∧ ∀ x, 0 ≤ re ⟪A x, x⟫_𝕜`, since `⟪A x, x⟫_𝕜 = ⟪x, A x⟫_𝕜` is real when `A` is
self-adjoint) and Mathlib's Loewner order `A ≤ B ↔ (B - A).IsPositive` on self-adjoint operators.
-/

open scoped InnerProductSpace Topology
open Filter Polynomial

namespace AnalysisBase.FunctionalAnalysis

section PositiveOperators

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Friedman's recursive polynomial sequence `q₀(X) = c X`, `q_{n+1} = q_n - q_n²`. -/
private noncomputable def friedmanIterPoly (c : ℝ) : ℕ → ℝ[X]
  | 0 => C c * X
  | n + 1 =>
    let q := friedmanIterPoly c n
    q - q ^ 2

/-- Conjugating a positive operator `P` on both sides by a self-adjoint operator `S` gives a
positive operator `S * P * S`. -/
private lemma isPositive_conj_selfAdjoint {P S : H →L[𝕜] H} (hP : P.IsPositive)
    (hS : IsSelfAdjoint S) : (S * P * S).IsPositive := by
  have h := hP.adjoint_conj S
  rwa [← ContinuousLinearMap.star_eq_adjoint, hS.star_eq] at h

/-- The square of a self-adjoint operator is positive. -/
private lemma isPositive_sq_of_isSelfAdjoint {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) :
    (S ^ 2).IsPositive := by
  simpa [sq] using isPositive_conj_selfAdjoint ContinuousLinearMap.isPositive_one hS

/-- Evaluating a real polynomial at a self-adjoint operator gives a self-adjoint operator. -/
private lemma isSelfAdjoint_aeval_real {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (p : ℝ[X]) :
    IsSelfAdjoint (aeval A (p.map (algebraMap ℝ 𝕜))) := by
  refine p.induction_on (fun r => ?_) (fun q₁ q₂ h₁ h₂ => ?_) (fun n r _ => ?_)
  · rw [map_C, aeval_C, Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
  · rw [Polynomial.map_add, map_add]
    exact h₁.add h₂
  · rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, RCLike.algebraMap_eq_ofReal]
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, (hA.pow (n + 1)).star_eq]

omit [CompleteSpace H] in
/-- Any operator commuting with `A` commutes with every real polynomial in `A`. -/
private lemma commute_aeval_real {A B : H →L[𝕜] H} (hBA : Commute B A) (p : ℝ[X]) :
    Commute B (aeval A (p.map (algebraMap ℝ 𝕜))) := by
  refine p.induction_on (fun r => ?_) (fun q₁ q₂ h₁ h₂ => ?_) (fun n r _ => ?_)
  · rw [map_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (Commute.one_right B).smul_right _
  · rw [Polynomial.map_add, map_add]
    exact h₁.add_right h₂
  · rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hBA.pow_right (n + 1)).smul_right _

/-- For a self-adjoint operator `S`, `re ⟪(S²) x, x⟫ = ‖S x‖²`. -/
private lemma re_inner_sq_apply_self {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (x : H) :
    RCLike.re ⟪(S ^ 2) x, x⟫_𝕜 = ‖S x‖ ^ 2 := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) (S x) x
  simp only [ContinuousLinearMap.coe_coe] at hsym
  rw [sq, mul_apply_eq_comp, hsym, inner_self_eq_norm_sq]

omit [CompleteSpace H] in
/-- Binomial expansion of `(U - V)²` for commuting operators `U` and `V`. -/
private lemma sub_sq_of_commute {U V : H →L[𝕜] H} (hUV : Commute U V) :
    (U - V) ^ 2 = U ^ 2 + V ^ 2 - (U * V + U * V) := by
  rw [sq, sq, sq, sub_mul, mul_sub, mul_sub, hUV.symm.eq]
  abel

end PositiveOperators

/-- Friedman, Lemma 6.6.1 (pp. 221-222): for any bounded positive operator `A` on a Hilbert space
`H`, there exists a sequence of polynomials `p n` with real coefficients such that the series of
squares `∑ (p n)(A)²` converges strongly to `A`, i.e.,
`∑ n ∈ Finset.range N, ((p n)(A)²) x → A x` as `N → ∞` for every `x ∈ H`.

Differences from the source's wording: sequences are indexed by `ℕ` starting at `0` rather than `1`,
each operator `A_n` in the book is written directly as `aeval A ((p n).map (algebraMap ℝ 𝕜))` for
`p n : ℝ[X]`, and the Hilbert space is over any `RCLike 𝕜` (`ℝ` or `ℂ`). -/
theorem exists_real_polynomial_tendsto_sum_sq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : A.IsPositive) :
    ∃ p : ℕ → ℝ[X], ∀ x : H,
      Tendsto (fun N => ∑ n ∈ Finset.range N, (aeval A ((p n).map (algebraMap ℝ 𝕜)) ^ 2) x)
        atTop (𝓝 (A x)) := by
  by_cases hA0 : A = 0
  · refine ⟨fun _ => 0, fun x => ?_⟩
    subst hA0
    simp only [Polynomial.map_zero, map_zero, zero_pow two_ne_zero, zero_apply,
      Finset.sum_const_zero]
    exact tendsto_const_nhds
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  let q : ℕ → ℝ[X] := friedmanIterPoly ‖A‖⁻¹
  let p : ℕ → ℝ[X] := fun n => C (Real.sqrt ‖A‖) * q n
  let B : ℕ → H →L[𝕜] H := fun n => aeval A ((q n).map (algebraMap ℝ 𝕜))
  have hB0 : B 0 = (algebraMap ℝ 𝕜 ‖A‖⁻¹) • A := by
    simp only [B, q, friedmanIterPoly, Polynomial.map_mul, map_C, map_X, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hBsucc : ∀ n, B (n + 1) = B n - B n ^ 2 := fun n => by
    simp only [B, q, friedmanIterPoly, Polynomial.map_sub, Polynomial.map_pow, map_sub, map_pow]
  have hp_sq : ∀ n, aeval A ((p n).map (algebraMap ℝ 𝕜)) ^ 2 = (algebraMap ℝ 𝕜 ‖A‖) • B n ^ 2 := by
    intro n
    have hp_eval : aeval A ((p n).map (algebraMap ℝ 𝕜)) =
        (algebraMap ℝ 𝕜 (Real.sqrt ‖A‖)) • B n := by
      simp only [p, B, Polynomial.map_mul, map_C, map_mul, aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hp_eval, _root_.smul_pow, ← map_pow, Real.sq_sqrt (norm_nonneg A)]
  have hB_bounds : ∀ n, (B n).IsPositive ∧ (1 - B n).IsPositive := by
    intro n
    induction n with
    | zero =>
      have hB0_pos : (B 0).IsPositive := by
        rw [hB0, RCLike.algebraMap_eq_ofReal]
        exact hA.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (norm_nonneg A)))
      have h1_sa : IsSelfAdjoint (1 : H →L[𝕜] H) := IsSelfAdjoint.one (H →L[𝕜] H)
      refine ⟨hB0_pos, ContinuousLinearMap.isPositive_def'.mpr ⟨h1_sa.sub
        hB0_pos.isSelfAdjoint, fun x => ?_⟩⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, hB0, smul_apply,
        RCLike.algebraMap_eq_ofReal, inner_sub_left, inner_smul_left, RCLike.conj_ofReal,
        map_sub, inner_self_eq_norm_sq, RCLike.re_ofReal_mul]
      have hre_le : RCLike.re ⟪A x, x⟫_𝕜 ≤ ‖A‖ * ‖x‖ ^ 2 :=
        calc RCLike.re ⟪A x, x⟫_𝕜 ≤ ‖⟪A x, x⟫_𝕜‖ := RCLike.re_le_norm _
          _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm _ _
          _ ≤ ‖A‖ * ‖x‖ * ‖x‖ := by gcongr; exact A.le_opNorm x
          _ = ‖A‖ * ‖x‖ ^ 2 := by ring
      have hinv_le : ‖A‖⁻¹ * RCLike.re ⟪A x, x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
        calc ‖A‖⁻¹ * RCLike.re ⟪A x, x⟫_𝕜 ≤ ‖A‖⁻¹ * (‖A‖ * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hre_le (inv_nonneg.mpr hAnorm.le)
          _ = ‖x‖ ^ 2 := inv_mul_cancel_left₀ hAnorm.ne' _
      linarith
    | succ n ih =>
      obtain ⟨hBn, h1Bn⟩ := ih
      have hBn_sa : IsSelfAdjoint (B n) := hBn.isSelfAdjoint
      have h1Bn_sa : IsSelfAdjoint (1 - B n) := h1Bn.isSelfAdjoint
      have h_id1 : B (n + 1) = (1 - B n) * B n * (1 - B n) + B n * (1 - B n) * B n := by
        rw [hBsucc, sq]
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
      have h_id2 : 1 - B (n + 1) = (1 - B n) + B n ^ 2 := by
        rw [hBsucc]
        abel
      refine ⟨?_, ?_⟩
      · rw [h_id1]
        exact (isPositive_conj_selfAdjoint hBn h1Bn_sa).add
          (isPositive_conj_selfAdjoint h1Bn hBn_sa)
      · rw [h_id2]
        exact h1Bn.add (isPositive_sq_of_isSelfAdjoint hBn_sa)
  have htelesc : ∀ N, ∑ k ∈ Finset.range N, B k ^ 2 = B 0 - B N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hBsucc]
      abel
  refine ⟨p, fun x => ?_⟩
  have hsum_le : ∀ N, ∑ k ∈ Finset.range N, ‖B k x‖ ^ 2 ≤ RCLike.re ⟪B 0 x, x⟫_𝕜 := by
    intro N
    have h1 : ∑ k ∈ Finset.range N, ‖B k x‖ ^ 2 =
        ∑ k ∈ Finset.range N, RCLike.re ⟪(B k ^ 2) x, x⟫_𝕜 :=
      Finset.sum_congr rfl fun k _ => (re_inner_sq_apply_self (hB_bounds k).1.isSelfAdjoint x).symm
    have h2 : ∑ k ∈ Finset.range N, RCLike.re ⟪(B k ^ 2) x, x⟫_𝕜 =
        RCLike.re ⟪(∑ k ∈ Finset.range N, B k ^ 2) x, x⟫_𝕜 := by
      rw [sum_apply, sum_inner, map_sum]
    rw [h1, h2, htelesc N, sub_apply, inner_sub_left, map_sub]
    linarith [(hB_bounds N).1.re_inner_nonneg_left x]
  have hsummable : Summable (fun k => ‖B k x‖ ^ 2) :=
    summable_of_sum_range_le (fun k => sq_nonneg _) hsum_le
  have hnorm_sq_zero : Tendsto (fun k => ‖B k x‖ ^ 2) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have hnorm_zero : Tendsto (fun k => ‖B k x‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_zero
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h
  have hBx_zero : Tendsto (fun k => B k x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hsum_B : Tendsto (fun N => ∑ k ∈ Finset.range N, (B k ^ 2) x) atTop (𝓝 (B 0 x)) := by
    have heq : (fun N => ∑ k ∈ Finset.range N, (B k ^ 2) x) = fun N => B 0 x - B N x := by
      ext N
      rw [← sum_apply, htelesc N, sub_apply]
    rw [heq]
    simpa using (tendsto_const_nhds (x := B 0 x)).sub hBx_zero
  have hsmul := hsum_B.const_smul (algebraMap ℝ 𝕜 ‖A‖)
  have hlim : (algebraMap ℝ 𝕜 ‖A‖) • B 0 x = A x := by
    rw [hB0, smul_apply, smul_smul, ← map_mul, mul_inv_cancel₀ hAnorm.ne', map_one, one_smul]
  rw [hlim] at hsmul
  refine hsmul.congr fun N => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [hp_sq n, smul_apply]

/-- Friedman, Corollary 6.6.2 (p. 222): if `A` and `B` are commuting bounded positive operators on
a Hilbert space `H`, then `A * B` is positive.

Difference from the source's wording: the Hilbert space is over any `RCLike 𝕜` (`ℝ` or `ℂ`), and
`AB = BA` is written as `Commute A B` (`A * B = B * A`). -/
theorem isPositive_mul_of_commute {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A B : H →L[𝕜] H}
    (hA : A.IsPositive) (hB : B.IsPositive) (hAB : Commute A B) :
    (A * B).IsPositive := by
  obtain ⟨p, hp⟩ := exists_real_polynomial_tendsto_sum_sq hA
  let T : ℕ → H →L[𝕜] H := fun n => aeval A ((p n).map (algebraMap ℝ 𝕜))
  have hT_sa : ∀ n, IsSelfAdjoint (T n) := fun n => isSelfAdjoint_aeval_real hA.isSelfAdjoint (p n)
  have hBT : ∀ n, Commute B (T n) := fun n => commute_aeval_real hAB.symm (p n)
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨(hA.isSelfAdjoint.commute_iff hB.isSelfAdjoint).mp hAB, fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hAB.eq, mul_apply_eq_comp]
  have hcont_inner : Continuous (fun y : H => RCLike.re ⟪B y, x⟫_𝕜) :=
    RCLike.continuous_re.comp ((B.continuous.inner continuous_const))
  have htend : Tendsto
      (fun N => RCLike.re ⟪B (∑ n ∈ Finset.range N, (T n ^ 2) x), x⟫_𝕜)
      atTop (𝓝 (RCLike.re ⟪B (A x), x⟫_𝕜)) :=
    (hcont_inner.tendsto (A x)).comp (hp x)
  refine ge_of_tendsto' htend fun N => ?_
  rw [map_sum, sum_inner, map_sum]
  refine Finset.sum_nonneg fun n _ => ?_
  have hBTx : B ((T n ^ 2) x) = T n (B (T n x)) := by
    calc B ((T n ^ 2) x) = (B * (T n * T n)) x := by rw [sq]; rfl
      _ = ((B * T n) * T n) x := by rw [mul_assoc]
      _ = ((T n * B) * T n) x := by rw [(hBT n).eq]
      _ = T n (B (T n x)) := rfl
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hT_sa n)) (B (T n x)) x
  simp only [ContinuousLinearMap.coe_coe] at hsym
  rw [hBTx, hsym]
  exact hB.re_inner_nonneg_left (T n x)

/-- Friedman, Corollary 6.6.3 (p. 223), Vigier's theorem: if `A : ℕ → H →L[𝕜] H` is a
monotone-increasing sequence of pairwise commuting bounded self-adjoint operators on a Hilbert
space `H`, and `B` is a bounded self-adjoint operator commuting with every `A n` such that
`A n ≤ B` for all `n`, then there exists a bounded self-adjoint operator `L` to which `A`
converges strongly (`∀ x, A n x → L x` as `n → ∞`).

Differences from the source's wording: the sequence is indexed by `ℕ` starting at `0` rather than
`1`, and the Hilbert space is over any `RCLike 𝕜` (`ℝ` or `ℂ`). Both `IsSelfAdjoint (A n)` and
`IsSelfAdjoint B` are stated explicitly, as in Friedman, because Mathlib's Loewner order `f ≤ g`
only requires `(g - f).IsPositive` and does not by itself force `f` or `g` to be self-adjoint. -/
theorem exists_isSelfAdjoint_tendsto_of_monotone_commute {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {A : ℕ → H →L[𝕜] H} {B : H →L[𝕜] H}
    (hA : ∀ n, IsSelfAdjoint (A n)) (hmono : Monotone A)
    (hAA : ∀ m n, Commute (A m) (A n)) (hB : IsSelfAdjoint B)
    (hBA : ∀ n, Commute B (A n)) (hAB : ∀ n, A n ≤ B) :
    ∃ L : H →L[𝕜] H, IsSelfAdjoint L ∧ ∀ x : H, Tendsto (fun n => A n x) atTop (𝓝 (L x)) := by
  let T : ℕ → H →L[𝕜] H := fun n => B - A n
  have hT_pos : ∀ n, (T n).IsPositive := fun n => ContinuousLinearMap.le_def.mp (hAB n)
  have hT_sa : ∀ n, IsSelfAdjoint (T n) := fun n => hB.sub (hA n)
  have hT_diff : ∀ {m n}, m ≤ n → (T m - T n).IsPositive := by
    intro m n hmn
    have heq : T m - T n = A n - A m := by simp only [T]; abel
    rw [heq]
    exact ContinuousLinearMap.le_def.mp (hmono hmn)
  have hTT : ∀ m n, Commute (T m) (T n) := fun m n =>
    (Commute.refl B).sub_right (hBA n) |>.sub_left ((hBA m).symm.sub_right (hAA m n))
  have hT_cauchy : ∀ x : H, CauchySeq (fun n => T n x) := by
    intro x
    let s : ℕ → ℝ := fun n => RCLike.re ⟪(T n ^ 2) x, x⟫_𝕜
    have hs_nonneg : ∀ n, 0 ≤ s n := fun n => by
      dsimp only [s]
      rw [re_inner_sq_apply_self (hT_sa n) x]
      exact sq_nonneg _
    have hs_step : ∀ {m n}, m ≤ n →
        s n ≤ RCLike.re ⟪(T m * T n) x, x⟫_𝕜 ∧ RCLike.re ⟪(T m * T n) x, x⟫_𝕜 ≤ s m := by
      intro m n hmn
      have h1 : ((T m - T n) * T m).IsPositive :=
        isPositive_mul_of_commute (hT_diff hmn) (hT_pos m)
          ((Commute.refl (T m)).sub_left (hTT n m))
      have h2 : ((T m - T n) * T n).IsPositive :=
        isPositive_mul_of_commute (hT_diff hmn) (hT_pos n)
          ((hTT m n).sub_left (Commute.refl (T n)))
      have h1x := h1.re_inner_nonneg_left x
      have h2x := h2.re_inner_nonneg_left x
      have e1 : (T m - T n) * T m = T m ^ 2 - T m * T n := by
        rw [sub_mul, sq, (hTT n m).eq]
      have e2 : (T m - T n) * T n = T m * T n - T n ^ 2 := by
        rw [sub_mul, sq]
      rw [e1, sub_apply, inner_sub_left, map_sub] at h1x
      rw [e2, sub_apply, inner_sub_left, map_sub] at h2x
      exact ⟨by linarith, by linarith⟩
    have hs_anti : Antitone s := fun m n hmn => (hs_step hmn).1.trans (hs_step hmn).2
    have hs_bdd : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hs_nonneg n⟩
    have hs_cauchy : CauchySeq s := (tendsto_atTop_ciInf hs_anti hs_bdd).cauchySeq
    have hnorm_bound : ∀ {m n}, m ≤ n → ‖T m x - T n x‖ ^ 2 ≤ s m - s n := by
      intro m n hmn
      have hsq : ‖(T m - T n) x‖ ^ 2 = RCLike.re ⟪((T m - T n) ^ 2) x, x⟫_𝕜 :=
        (re_inner_sq_apply_self ((hT_sa m).sub (hT_sa n)) x).symm
      rw [← sub_apply, hsq, sub_sq_of_commute (hTT m n), sub_apply, add_apply, add_apply,
        inner_sub_left, inner_add_left, inner_add_left, map_sub, map_add, map_add]
      have hmid := (hs_step hmn).1
      dsimp only [s] at hmid ⊢
      linarith
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hdist := hN m hm n hn
    rw [Real.dist_eq] at hdist
    have hsq_lt : ‖T m x - T n x‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · have hb := hnorm_bound hmn
        have habs : s m - s n ≤ |s m - s n| := le_abs_self _
        linarith
      · rw [norm_sub_rev]
        have hb := hnorm_bound hnm
        have habs : s n - s m ≤ |s m - s n| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hT_cauchy x)
  have hf : ∀ x : H, Tendsto (fun n => A n x) atTop (𝓝 (B x - g x)) := fun x => by
    have heq : (fun n => A n x) = fun n => B x - T n x := by
      ext n
      simp [T]
    rw [heq]
    exact (tendsto_const_nhds (x := B x)).sub (hg x)
  let L : H →L[𝕜] H := continuousLinearMapOfTendsto A (tendsto_pi_nhds.mpr hf)
  have hL_tendsto : ∀ x : H, Tendsto (fun n => A n x) atTop (𝓝 (L x)) := hf
  refine ⟨L, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_, hL_tendsto⟩
  simp only [ContinuousLinearMap.coe_coe]
  have h1 : Tendsto (fun n => ⟪A n x, y⟫_𝕜) atTop (𝓝 ⟪L x, y⟫_𝕜) :=
    (hL_tendsto x).inner tendsto_const_nhds
  have h2 : Tendsto (fun n => ⟪x, A n y⟫_𝕜) atTop (𝓝 ⟪x, L y⟫_𝕜) :=
    tendsto_const_nhds.inner (hL_tendsto y)
  have heq : (fun n => ⟪A n x, y⟫_𝕜) = fun n => ⟪x, A n y⟫_𝕜 := by
    ext n
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hA n)) x y
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end AnalysisBase.FunctionalAnalysis
