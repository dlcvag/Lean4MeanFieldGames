/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.PositiveOperators
import AnalysisBase.FunctionalAnalysis.SelfAdjointOrderHelpers

/-!
# Positive square root and positive-part projection

Friedman, *Foundations of Modern Analysis*, §6.6 (pp. 223–225): Lemma 6.6.5
(`orthogonalProjection_ker_sub_selfAdjoint_sq_eq`), the positive square root of a positive
operator (Theorem 6.6.4) and the positive-part projection of a self-adjoint operator
(Lemma 6.6.6, `exists_posPart_projection`). Split from
`AnalysisBase.FunctionalAnalysis.SpectralFamily`.
-/

open scoped InnerProductSpace Topology
open Filter Set

namespace AnalysisBase.FunctionalAnalysis

/-! ## 2. Lemma 6.6.5 (Friedman, p. 224) -/

/-- **Friedman, Lemma 6.6.5 (p. 224)**: Let `A` and `B` be bounded self-adjoint operators on a
Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`) with `A * B = B * A` and `A ^ 2 = B ^ 2`. Let `P` be the
orthogonal projection (`Submodule.starProjection`) onto `L = ker (A - B)`. Then:
1. Any bounded linear operator `D` that commutes with `A - B` commutes with `P`;
2. `A x = 0` implies `P x = x`;
3. `A = (2 • P - 1) * B`. -/
theorem orthogonalProjection_ker_sub_selfAdjoint_sq_eq {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAB : Commute A B) (hsq : A ^ 2 = B ^ 2) :
    have : CompleteSpace (A - B).ker :=
      (ContinuousLinearMap.isClosed_ker (A - B)).completeSpace_coe
    let P : H →L[𝕜] H := (A - B).ker.starProjection
    (∀ D : H →L[𝕜] H, Commute D (A - B) → Commute D P) ∧
    (∀ x : H, A x = 0 → P x = x) ∧
    A = (2 • P - 1) * B := by
  intro hcompL P
  let L : Submodule 𝕜 H := (A - B).ker
  have hP_proj : IsStarProjection P := isStarProjection_starProjection
  have hP_sa : IsSelfAdjoint P := hP_proj.isSelfAdjoint
  have hAB_sa : IsSelfAdjoint (A - B) := hA.sub hB
  -- Helper: if `C` commutes with `A - B`, then `P * C * P = C * P`.
  have hPCP : ∀ C : H →L[𝕜] H, Commute C (A - B) → P * C * P = C * P := by
    intro C hC
    ext x
    have hPx_mem : P x ∈ L := Submodule.starProjection_apply_mem L x
    have hCPx_mem : C (P x) ∈ L := by
      change (A - B) (C (P x)) = 0
      have hcomm : (A - B) (C (P x)) = C ((A - B) (P x)) := by
        simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun T => T (P x)) hC.symm.eq
      rw [hcomm, show (A - B) (P x) = 0 from hPx_mem, map_zero]
    change P (C (P x)) = C (P x)
    exact L.starProjection_eq_self_iff.mpr hCPx_mem
  refine ⟨?_, ?_, ?_⟩
  · -- (i) Any bounded operator `D` commuting with `A - B` commutes with `P`.
    intro D hD
    have hDstar : Commute (star D) (A - B) := by
      have h1 := congrArg star hD.eq
      rw [star_mul, star_mul, hAB_sa.star_eq] at h1
      exact h1.symm
    have h1 : P * D * P = D * P := hPCP D hD
    have h2 : P * star D * P = star D * P := hPCP (star D) hDstar
    have h3 : P * D = P * D * P := by
      have h := congrArg star h2
      simpa only [star_mul, star_star, hP_sa.star_eq, mul_assoc] using h.symm
    rw [Commute, SemiconjBy, ← h1, ← h3]
  · -- (ii) `A x = 0` implies `P x = x`.
    intro x hx
    have hBx0 : B x = 0 := by
      have hnorm : ‖B x‖ ^ 2 = 0 := by
        rw [← re_inner_sq_self hB x, ← hsq, re_inner_sq_self hA x, hx, norm_zero,
            zero_pow two_ne_zero]
      have : ‖B x‖ = 0 := by nlinarith [norm_nonneg (B x)]
      exact norm_eq_zero.mp this
    have hmem : x ∈ L := by
      change (A - B) x = 0
      rw [ContinuousLinearMap.sub_apply, hx, hBx0, sub_zero]
    exact L.starProjection_eq_self_iff.mpr hmem
  · -- (iii) `A = (2 • P - 1) * B`.
    have hP_add : P * (A + B) = A + B := by
      ext x
      have hmem : (A + B) x ∈ L := by
        change (A - B) ((A + B) x) = 0
        have hprod : (A - B) * (A + B) = 0 := by
          rw [sub_mul, mul_add, mul_add, ← sq, ← sq, hsq, hAB.eq]
          abel
        simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply] using
          congrArg (fun T => T x) hprod
      exact L.starProjection_eq_self_iff.mpr hmem
    have hP_sub : P * (A - B) = 0 := by
      ext x
      have hzero_inner : ∀ y : H, ⟪P ((A - B) x), y⟫_𝕜 = 0 := by
        intro y
        rw [inner_selfAdjoint_left hP_sa, inner_selfAdjoint_left hAB_sa]
        have hPy : (A - B) (P y) = 0 := Submodule.starProjection_apply_mem L y
        rw [hPy, inner_zero_right]
      have hself := hzero_inner (P ((A - B) x))
      exact inner_self_eq_zero.mp hself
    have hdiff : P * (A + B) - P * (A - B) = A + B := by rw [hP_add, hP_sub, sub_zero]
    have h2PB : 2 • (P * B) = A + B := by
      rw [two_smul]
      calc P * B + P * B = P * (A + B) - P * (A - B) := by rw [mul_add, mul_sub]; abel
        _ = A + B := hdiff
    rw [sub_mul, one_mul, smul_mul_assoc, h2PB]
    abel

/-! ## 3. Positive square root (Theorem 6.6.4) and positive-part projection (Lemma 6.6.6) -/

/-- Recursive sequence `B₀ = 0`, `B_{n+1} = B_n + (1/2) (T - B_n²)` for the square root of `T`
(Friedman, Theorem 6.6.4, pp. 223–224). -/
private noncomputable def sqrtIter {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) : ℕ → H →L[𝕜] H
  | 0 => 0
  | n + 1 =>
    let B := sqrtIter T n
    B + (((1 / 2 : ℝ) : 𝕜)) • (T - B ^ 2)

/-- **Friedman, Theorem 6.6.4 (pp. 223–224)**: every bounded positive operator `T` on a Hilbert
space `H` over `𝕜` (`ℝ` or `ℂ`) admits a positive square root `B` that commutes with every bounded
operator commuting with `T`. -/
private theorem exists_positive_sqrt {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H} (hT : T.IsPositive) :
    ∃ B : H →L[𝕜] H, B.IsPositive ∧ B ^ 2 = T ∧
      ∀ D : H →L[𝕜] H, Commute D T → Commute D B := by
  have h1_sa : IsSelfAdjoint (1 : H →L[𝕜] H) := IsSelfAdjoint.one (H →L[𝕜] H)
  -- First reduce to `0 ≤ S ≤ 1` by scaling `S = c² • T` with `c = (‖T‖ + 1)⁻¹ > 0`.
  let c : ℝ := (‖T‖ + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  let S : H →L[𝕜] H := ((c ^ 2 : ℝ) : 𝕜) • T
  have hS_pos : S.IsPositive := isPositive_ofReal_smul (sq_nonneg c) hT
  have hS_le_one : S ≤ (1 : H →L[𝕜] H) := by
    rw [le_iff_re_inner_le hS_pos.isSelfAdjoint h1_sa]
    intro x
    rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq, ContinuousLinearMap.smul_apply,
      inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    have h1 : RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖T‖ * ‖x‖ ^ 2 := by
      calc RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm (T x) x
        _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
        _ = ‖T‖ * ‖x‖ ^ 2 := by ring
    have hc2 : c ^ 2 * ‖T‖ ≤ 1 := by
      have hle1 : c * ‖T‖ ≤ 1 := by
        dsimp only [c]
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖T‖ + 1)]
        linarith
      have hcle1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg T])
      nlinarith [norm_nonneg T]
    nlinarith [sq_nonneg ‖x‖, h1, hc2]
  -- Properties of `B n := sqrtIter S n`.
  let B : ℕ → H →L[𝕜] H := sqrtIter S
  have hcomm_D : ∀ n, ∀ D : H →L[𝕜] H, Commute D S → Commute D (B n) := by
    intro n
    induction n with
    | zero => intro D _; exact Commute.zero_right D
    | succ n ih =>
      intro D hDS
      dsimp only [B, sqrtIter]
      exact (ih D hDS).add_right ((hDS.sub_right ((ih D hDS).pow_right 2)).smul_right _)
  have hsa : ∀ n, IsSelfAdjoint (B n) := by
    intro n
    induction n with
    | zero => exact IsSelfAdjoint.zero _
    | succ n ih =>
      dsimp only [B, sqrtIter]
      refine ih.add ?_
      have hhalf_sa : IsSelfAdjoint ((((1 / 2 : ℝ) : 𝕜)) • (S - sqrtIter S n ^ 2)) := by
        rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
          (hS_pos.isSelfAdjoint.sub (ih.pow 2)).star_eq]
      exact hhalf_sa
  have hBS : ∀ n, Commute (B n) S := fun n => (hcomm_D n S (Commute.refl S)).symm
  have hBB : ∀ m n, Commute (B m) (B n) := fun m n => hcomm_D n (B m) (hBS m)
  -- Inductive invariants: `0 ≤ B n`, `B n ≤ 1`, `B n ^ 2 ≤ S`.
  have hinv : ∀ n, (B n).IsPositive ∧ B n ≤ 1 ∧ B n ^ 2 ≤ S := by
    intro n
    induction n with
    | zero =>
      refine ⟨ContinuousLinearMap.isPositive_zero, ?_, ?_⟩
      · dsimp only [B, sqrtIter]
        rw [ContinuousLinearMap.le_def, sub_zero]
        exact ContinuousLinearMap.isPositive_one
      · dsimp only [B, sqrtIter]
        rw [zero_pow two_ne_zero, ContinuousLinearMap.le_def, sub_zero]
        exact hS_pos
    | succ n ih =>
      rcases ih with ⟨hBn_pos, hBn_le1, hBn2_leS⟩
      have hdiff_pos : (S - B n ^ 2).IsPositive := ContinuousLinearMap.le_def.mp hBn2_leS
      have h1Bn_pos : (1 - B n).IsPositive := ContinuousLinearMap.le_def.mp hBn_le1
      have h1S_pos : (1 - S).IsPositive := ContinuousLinearMap.le_def.mp hS_le_one
      have hhalf_pos : ((((1 / 2 : ℝ) : 𝕜)) • (S - B n ^ 2)).IsPositive :=
        isPositive_ofReal_smul (by norm_num) hdiff_pos
      have hBn1_pos : (B (n + 1)).IsPositive := by
        dsimp only [B, sqrtIter]
        exact hBn_pos.add hhalf_pos
      have h2k : (((1 / 2 : ℝ) : 𝕜)) + (((1 / 2 : ℝ) : 𝕜)) = 1 := by
        have h : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
        exact_mod_cast h
      have h4k : (((1 / 2 : ℝ) : 𝕜)) * (((1 / 2 : ℝ) : 𝕜)) = (((1 / 4 : ℝ) : 𝕜)) := by
        have h : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
        exact_mod_cast h
      have hsq1 : (1 - B n) ^ 2 = 1 - (B n + B n) + B n ^ 2 := by
        rw [sq, sub_mul, one_mul, mul_sub, mul_one, ← sq]; abel
      have hBn1_le1 : B (n + 1) ≤ 1 := by
        rw [le_iff_re_inner_le (hsa (n + 1)) h1_sa]
        intro x
        have hid : (1 - B (n + 1)) =
            (((1 / 2 : ℝ) : 𝕜)) • (1 - S) + (((1 / 2 : ℝ) : 𝕜)) • (1 - B n) ^ 2 := by
          symm
          dsimp only [B, sqrtIter]
          rw [hsq1, ← smul_add]
          have hcomb : (1 - S) + (1 - (B n + B n) + B n ^ 2) =
              (1 + 1) - (B n + B n) - (S - B n ^ 2) := by abel
          rw [hcomb, smul_sub, smul_sub]
          have hhalf_double : ∀ X : H →L[𝕜] H, (((1 / 2 : ℝ) : 𝕜)) • (X + X) = X := fun X => by
            rw [smul_add, ← add_smul, h2k, one_smul]
          rw [hhalf_double 1, hhalf_double (B n)]
          abel
        have hpos1 : (1 - B (n + 1)).IsPositive := by
          rw [hid]
          exact (isPositive_ofReal_smul (by norm_num) h1S_pos).add
            (isPositive_ofReal_smul (by norm_num)
                (isPositive_sq_of_isSelfAdjoint' (h1_sa.sub (hsa n))))
        have hnn := hpos1.re_inner_nonneg_left x
        rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub] at hnn
        linarith
      have hBn1_sq : B (n + 1) ^ 2 ≤ S := by
        let Δ := S - B n ^ 2
        have hcomm_Δ : Commute (B n) Δ := (hBS n).sub_right (Commute.refl (B n) |>.pow_right 2)
        have hfact : S - B (n + 1) ^ 2 =
            Δ * ((1 - B n) - (((1 / 4 : ℝ) : 𝕜)) • Δ) := by
          have hstep : B (n + 1) = B n + (((1 / 2 : ℝ) : 𝕜)) • Δ := rfl
          have hsum_half : (((1 / 2 : ℝ) : 𝕜)) • (Δ * B n) + (((1 / 2 : ℝ) : 𝕜)) • (Δ * B n) =
              Δ * B n := by rw [← add_smul, h2k, one_smul]
          rw [hstep, sq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            mul_smul_comm, smul_smul, h4k, hcomm_Δ.eq, mul_sub Δ (1 - B n), mul_sub Δ 1 (B n),
            mul_one, mul_smul_comm]
          have hsqB : B n * B n = S - Δ := by dsimp only [Δ]; rw [← sq]; abel
          rw [hsqB]
          calc S - (S - Δ + (((1 / 2 : ℝ) : 𝕜)) • (Δ * B n) +
                ((((1 / 2 : ℝ) : 𝕜)) • (Δ * B n) + (((1 / 4 : ℝ) : 𝕜)) • (Δ * Δ)))
              = Δ - ((((1 / 2 : ℝ) : 𝕜)) • (Δ * B n) + (((1 / 2 : ℝ) : 𝕜)) • (Δ * B n)) -
                (((1 / 4 : ℝ) : 𝕜)) • (Δ * Δ) := by abel
            _ = Δ - Δ * B n - (((1 / 4 : ℝ) : 𝕜)) • (Δ * Δ) := by rw [hsum_half]
        have hfactor2_pos : ((1 - B n) - (((1 / 4 : ℝ) : 𝕜)) • Δ).IsPositive := by
          have h2_sub : ((2 : ℝ) : 𝕜) • (1 - B n) - Δ = (1 - S) + (1 - B n) ^ 2 := by
            dsimp only [Δ]
            have h2s : ((2 : ℝ) : 𝕜) • (1 - B n) = (1 - B n) + (1 - B n) := by
              have h2eq : ((2 : ℝ) : 𝕜) = 1 + 1 := by
                exact_mod_cast (by norm_num : (2 : ℝ) = 1 + 1)
              rw [h2eq, add_smul, one_smul]
            rw [hsq1, h2s]
            abel
          have h2_pos : (((2 : ℝ) : 𝕜) • (1 - B n) - Δ).IsPositive := by
            rw [h2_sub]
            exact h1S_pos.add (isPositive_sq_of_isSelfAdjoint' (h1_sa.sub (hsa n)))
          have hdecomp : (1 - B n) - (((1 / 4 : ℝ) : 𝕜)) • Δ =
              (((1 / 2 : ℝ) : 𝕜)) • (1 - B n) +
                (((1 / 4 : ℝ) : 𝕜)) • (((2 : ℝ) : 𝕜) • (1 - B n) - Δ) := by
            symm
            rw [smul_sub (((1 / 4 : ℝ) : 𝕜)), smul_smul]
            have h42 : (((1 / 4 : ℝ) : 𝕜)) * ((2 : ℝ) : 𝕜) = (((1 / 2 : ℝ) : 𝕜)) := by
              have h : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
              exact_mod_cast h
            rw [h42, ← add_sub_assoc, ← add_smul, h2k, one_smul]
          rw [hdecomp]
          exact (isPositive_ofReal_smul (by norm_num) h1Bn_pos).add
            (isPositive_ofReal_smul (by norm_num) h2_pos)
        rw [ContinuousLinearMap.le_def, hfact]
        exact isPositive_mul_of_commute hdiff_pos hfactor2_pos
          (((Commute.one_right Δ).sub_right hcomm_Δ.symm).sub_right
            ((Commute.refl Δ).smul_right _))
      exact ⟨hBn1_pos, hBn1_le1, hBn1_sq⟩
  have hmono : Monotone B := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [ContinuousLinearMap.le_def]
    have hsub : B (n + 1) - B n = (((1 / 2 : ℝ) : 𝕜)) • (S - B n ^ 2) := by
      dsimp only [B, sqrtIter]; abel
    rw [hsub]
    exact isPositive_ofReal_smul (by norm_num) (ContinuousLinearMap.le_def.mp (hinv n).2.2)
  obtain ⟨L, hL_sa, hL_tend⟩ := exists_isSelfAdjoint_tendsto_of_monotone_commute hsa hmono hBB
    h1_sa (fun n => Commute.one_left (B n)) (fun n => (hinv n).2.1)
  have hL_pos : L.IsPositive := by
    refine isPositive_of_isSelfAdjoint hL_sa fun x => ?_
    have ht : Tendsto (fun n => RCLike.re ⟪B n x, x⟫_𝕜) atTop (𝓝 (RCLike.re ⟪L x, x⟫_𝕜)) :=
      (RCLike.continuous_re.tendsto _).comp ((hL_tend x).inner tendsto_const_nhds)
    exact ge_of_tendsto' ht fun n => (hinv n).1.re_inner_nonneg_left x
  have hL_comm : ∀ D : H →L[𝕜] H, Commute D T → Commute D L := by
    intro D hDT
    have hDS : Commute D S := hDT.smul_right _
    ext x
    have h1 : Tendsto (fun n => D (B n x)) atTop (𝓝 (D (L x))) :=
      (D.continuous.tendsto _).comp (hL_tend x)
    have h2 : Tendsto (fun n => B n (D x)) atTop (𝓝 (L (D x))) := hL_tend (D x)
    have heq : (fun n => D (B n x)) = fun n => B n (D x) := by
      ext n
      simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun U => U x) (hcomm_D n D hDS).eq
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  -- Show `L ^ 2 = S`: first `B n ^ 2 x → L ^ 2 x` since `‖B n‖ ≤ 1`.
  have hBn_norm : ∀ n, ‖B n‖ ≤ 1 := fun n => by
    refine norm_le_of_selfAdjoint_bounds (hsa n) zero_le_one ?_ (by simpa using (hinv n).2.1)
    rw [le_iff_re_inner_le ((isSelfAdjoint_ofReal_smul_one (1 : ℝ)).neg) (hsa n)]
    intro x
    rw [ContinuousLinearMap.neg_apply, inner_neg_left, map_neg, re_inner_ofReal_smul_one, one_mul]
    linarith [(hinv n).1.re_inner_nonneg_left x, sq_nonneg ‖x‖]
  have hL2 : L ^ 2 = S := by
    ext x
    have hsq_tend : Tendsto (fun n => (B n ^ 2) x) atTop (𝓝 ((L ^ 2) x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 := Metric.tendsto_atTop.mp (hL_tend (L x)) (ε / 2) (half_pos hε)
      have h2 := Metric.tendsto_atTop.mp (hL_tend x) (ε / 2) (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := h1
      obtain ⟨N₂, hN₂⟩ := h2
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hsplit : (B n ^ 2) x - (L ^ 2) x =
          B n (B n x - L x) + (B n (L x) - L (L x)) := by
        rw [sq, sq, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub]; abel
      rw [hsplit]
      have ha : ‖B n (B n x - L x)‖ ≤ ‖B n x - L x‖ := by
        calc ‖B n (B n x - L x)‖ ≤ ‖B n‖ * ‖B n x - L x‖ := (B n).le_opNorm _
          _ ≤ 1 * ‖B n x - L x‖ := mul_le_mul_of_nonneg_right (hBn_norm n) (norm_nonneg _)
          _ = ‖B n x - L x‖ := one_mul _
      have hb : ‖B n x - L x‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
      have hc : ‖B n (L x) - L (L x)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
      calc ‖B n (B n x - L x) + (B n (L x) - L (L x))‖
          ≤ ‖B n (B n x - L x)‖ + ‖B n (L x) - L (L x)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    have hsucc : Tendsto (fun n => B (n + 1) x) atTop (𝓝 (L x)) :=
      (hL_tend x).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n => B n x + (((1 / 2 : ℝ) : 𝕜)) • (S x - (B n ^ 2) x)) atTop
        (𝓝 (L x + (((1 / 2 : ℝ) : 𝕜)) • (S x - (L ^ 2) x))) :=
      (hL_tend x).add (tendsto_const_nhds.smul (tendsto_const_nhds.sub hsq_tend))
    have heq_fn : (fun n => B (n + 1) x) =
        fun n => B n x + (((1 / 2 : ℝ) : 𝕜)) • (S x - (B n ^ 2) x) := by
      ext n; rfl
    rw [heq_fn] at hsucc
    have huniq := tendsto_nhds_unique hsucc hrhs
    have hzero : (((1 / 2 : ℝ) : 𝕜)) • (S x - (L ^ 2) x) = 0 := by
      have := congrArg (fun v => v - L x) huniq
      simpa using this.symm
    have h2ne : (((1 / 2 : ℝ) : 𝕜)) ≠ 0 := by
      have h : (1 / 2 : ℝ) ≠ 0 := by norm_num
      exact_mod_cast h
    have hsub0 : S x - (L ^ 2) x = 0 := (smul_eq_zero.mp hzero).resolve_left h2ne
    exact (sub_eq_zero.mp hsub0).symm
  -- Rescale back: `B_out = c⁻¹ • L`.
  refine ⟨((c⁻¹ : ℝ) : 𝕜) • L, isPositive_ofReal_smul (inv_nonneg.mpr hc_pos.le) hL_pos, ?_, ?_⟩
  · rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq L, hL2]
    dsimp only [S]
    rw [smul_smul]
    have hcc : ((c⁻¹ : ℝ) : 𝕜) * ((c⁻¹ : ℝ) : 𝕜) * ((c ^ 2 : ℝ) : 𝕜) = 1 := by
      have : c⁻¹ * c⁻¹ * c ^ 2 = 1 := by field_simp [hc_pos.ne']
      exact_mod_cast this
    rw [hcc, one_smul]
  · intro D hDT
    exact (hL_comm D hDT).smul_right _

/-- **Friedman, Lemma 6.6.6 (p. 225)**: for any bounded self-adjoint operator `A` on a Hilbert
space `H`, there exists an orthogonal projection `Eplus` such that:
1. every bounded operator commuting with `A` commutes with `Eplus`;
2. `A * Eplus ≥ 0` and `A * (1 - Eplus) ≤ 0`;
3. `A x = 0 → Eplus x = x`. -/
theorem exists_posPart_projection {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) :
    ∃ Eplus : H →L[𝕜] H, IsStarProjection Eplus ∧
      (∀ D : H →L[𝕜] H, Commute D A → Commute D Eplus) ∧
      (A * Eplus).IsPositive ∧ (-(A * (1 - Eplus))).IsPositive ∧
      (∀ x : H, A x = 0 → Eplus x = x) := by
  have hA2_pos : (A ^ 2).IsPositive := isPositive_sq_of_isSelfAdjoint' hA
  obtain ⟨B, hB_pos, hB2, hB_comm⟩ := exists_positive_sqrt hA2_pos
  have hAB : Commute A B := hB_comm A (Commute.refl A |>.pow_right 2)
  haveI : CompleteSpace (A - B).ker :=
    (ContinuousLinearMap.isClosed_ker (A - B)).completeSpace_coe
  let P : H →L[𝕜] H := (A - B).ker.starProjection
  have hP_proj : IsStarProjection P := isStarProjection_starProjection
  obtain ⟨hP_comm, hP_ker, hA_eq⟩ :=
    orthogonalProjection_ker_sub_selfAdjoint_sq_eq hA hB_pos.isSelfAdjoint hAB hB2.symm
  have hP_comm_A : ∀ D : H →L[𝕜] H, Commute D A → Commute D P := by
    intro D hDA
    have hDB : Commute D B := hB_comm D (hDA.pow_right 2)
    exact hP_comm D (hDA.sub_right hDB)
  have hPB : Commute P B := (hP_comm_A B hAB.symm).symm
  have hAE : A * P = B * P := by
    rw [hA_eq, mul_assoc, hPB.symm.eq, ← mul_assoc, sub_mul, one_mul, smul_mul_assoc,
      hP_proj.isIdempotentElem.eq, two_smul, add_sub_cancel_right, hPB.eq]
  have hA1E : -(A * (1 - P)) = (1 - P) * B := by
    rw [hA_eq, mul_assoc, ((Commute.one_left B).sub_left hPB).symm.eq, ← mul_assoc]
    have hcalc : -((2 • P - 1) * (1 - P)) = 1 - P := by
      rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc,
        hP_proj.isIdempotentElem.eq, two_smul]
      abel
    rw [← neg_mul, hcalc]
  refine ⟨P, hP_proj, hP_comm_A, ?_, ?_, hP_ker⟩
  · rw [hAE]
    exact isPositive_mul_of_commute hB_pos (isPositive_of_isStarProjection hP_proj) hPB.symm
  · rw [hA1E]
    exact isPositive_mul_of_commute
        (isPositive_of_isStarProjection (isStarProjection_one_sub hP_proj))
      hB_pos ((Commute.one_left B).sub_left hPB)


end AnalysisBase.FunctionalAnalysis
