/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The method of continuity

This module formalizes the method of continuity (Gilbarg–Trudinger, Theorem 5.2, §5.2) for
continuous linear operators between normed spaces, together with its Banach invertibility
corollary:

* `AnalysisBase.FunctionalAnalysis.continuousLinearEquiv_of_surjective_of_norm_le`:
  a surjective continuous linear map `L : E →L[𝕜] F` satisfying `‖x‖ ≤ C * ‖L x‖` (`C ≥ 0`)
  induces a continuous linear equivalence `e : E ≃L[𝕜] F` with `‖e.symm‖ ≤ C` (without assuming
  completeness of `E` or `F`).
* `AnalysisBase.FunctionalAnalysis.surjective_add_of_norm_mul_lt_one`:
  perturbation stability of surjectivity for `L + P` when `E` is complete, `‖x‖ ≤ C * ‖L x‖`,
  and `C * ‖P‖ < 1`, proved via Banach's contraction mapping theorem (`ContractingWith`).
* `AnalysisBase.FunctionalAnalysis.method_of_continuity_surjective_iff`:
  if `E` is a Banach space, `F` is a normed space over `𝕜` (`RCLike 𝕜`), and
  `‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁) x‖` for all `t ∈ [0, 1]` and `x : E`, then
  `L₀` is surjective iff `L₁` is surjective.
* `AnalysisBase.FunctionalAnalysis.method_of_continuity_surjective_iff_lineMap`:
  equivalent form written with `AffineMap.lineMap`.
* `AnalysisBase.FunctionalAnalysis.method_of_continuity_equiv_of_surjective` and
  `AnalysisBase.FunctionalAnalysis.method_of_continuity_equiv`:
  the continuous linear equivalence forms used for linear PDE and Cauchy problems.
-/

open scoped NNReal

namespace AnalysisBase.FunctionalAnalysis

/-- A surjective continuous linear map `L : E →L[𝕜] F` satisfying `‖x‖ ≤ C * ‖L x‖` for all
`x : E` with `0 ≤ C` lifts to a continuous linear equivalence `e : E ≃L[𝕜] F` equal to `L` as a
continuous linear map and satisfying `‖(e.symm : F →L[𝕜] E)‖ ≤ C`. Neither `CompleteSpace E`
nor `CompleteSpace F` is required. -/
theorem continuousLinearEquiv_of_surjective_of_norm_le {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L : E →L[𝕜] F) (hsurj : Function.Surjective L) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : E, ‖x‖ ≤ C * ‖L x‖) :
    ∃ e : E ≃L[𝕜] F, (e : E →L[𝕜] F) = L ∧ ‖(e.symm : F →L[𝕜] E)‖ ≤ C := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact norm_le_zero_iff.mp (by simpa [hx] using hbound x)
  let e₀ : E ≃ₗ[𝕜] F := LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩
  let e : E ≃L[𝕜] F := LinearEquiv.toContinuousLinearEquivOfBounds e₀ ‖L‖ C
    (fun x => L.le_opNorm x)
    (fun y => by
      have hy : L (e₀.symm y) = y := e₀.apply_symm_apply y
      simpa [hy] using hbound (e₀.symm y))
  refine ⟨e, ?_, ?_⟩
  · ext x
    rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
    have hy : L (e.symm y) = y := e.apply_symm_apply y
    simpa [hy] using hbound (e.symm y)

/-- **Uniform-step surjectivity under small perturbations.** If `E` is complete, `L : E →L[𝕜] F`
is surjective, `‖x‖ ≤ C * ‖L x‖` for all `x : E` with `0 ≤ C`, and `C * ‖P‖ < 1`, then `L + P`
is surjective. -/
theorem surjective_add_of_norm_mul_lt_one {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L P : E →L[𝕜] F) (hsurj : Function.Surjective L) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : E, ‖x‖ ≤ C * ‖L x‖) (hP : C * ‖P‖ < 1) :
    Function.Surjective (L + P) := by
  obtain ⟨e, he, hinv⟩ := continuousLinearEquiv_of_surjective_of_norm_le L hsurj hC hbound
  intro y
  let Φ : E → E := fun x => e.symm (y - P x)
  let K : ℝ≥0 := ⟨C * ‖P‖, mul_nonneg hC (norm_nonneg P)⟩
  have hK : K < 1 := by exact_mod_cast hP
  have hLip : LipschitzWith K Φ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Φ x₁ - Φ x₂ = e.symm (-P (x₁ - x₂)) := by
      simp only [Φ, ← map_sub]
      congr 1
      rw [map_sub]
      abel
    rw [hdiff]
    calc ‖e.symm (-P (x₁ - x₂))‖
        ≤ ‖(e.symm : F →L[𝕜] E)‖ * ‖-P (x₁ - x₂)‖ := (e.symm : F →L[𝕜] E).le_opNorm _
      _ ≤ C * ‖-P (x₁ - x₂)‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = C * ‖P (x₁ - x₂)‖ := by rw [norm_neg]
      _ ≤ C * (‖P‖ * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (P.le_opNorm _) hC
      _ = (K : ℝ) * ‖x₁ - x₂‖ := by rw [← mul_assoc]; rfl
  have hΦ : ContractingWith K Φ := ⟨hK, hLip⟩
  let x : E := hΦ.fixedPoint Φ
  have hx : Φ x = x := hΦ.fixedPoint_isFixedPt
  refine ⟨x, ?_⟩
  have hex : e x = y - P x := by
    simpa [Φ] using congrArg e hx.symm
  have he_apply : e x = L x := congrArg (fun f : E →L[𝕜] F => f x) he
  have hLx : L x = y - P x := he_apply.symm.trans hex
  simp [hLx]

private lemma surjective_one_of_surjective_zero {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L₀ L₁ : E →L[𝕜] F) {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁) x‖)
    (h0 : Function.Surjective L₀) : Function.Surjective L₁ := by
  by_cases hsub : Subsingleton E
  · intro y
    obtain ⟨x, hx⟩ := h0 y
    have hx0 : x = 0 := Subsingleton.elim x 0
    refine ⟨0, ?_⟩
    calc L₁ 0 = 0 := map_zero L₁
      _ = L₀ 0 := (map_zero L₀).symm
      _ = L₀ x := by rw [hx0]
      _ = y := hx
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hC : 0 < C := lt_of_not_ge fun hC_le => by
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
      have hb0 := hbound 0 ⟨le_rfl, zero_le_one⟩ x₀
      have hle0 : C * ‖((1 - ((0 : ℝ) : 𝕜)) • L₀ + ((0 : ℝ) : 𝕜) • L₁) x₀‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC_le (norm_nonneg _)
      linarith
    let δ : ℝ := 1 / (2 * C * (‖L₁ - L₀‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    let L : ℝ → (E →L[𝕜] F) := fun t => (1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁
    have hstep : ∀ k : ℕ, k ≤ M → Function.Surjective (L ((k : ℝ) / (M : ℝ))) := by
      intro k hk
      induction k with
      | zero =>
        have hL0 : L (((0 : ℕ) : ℝ) / (M : ℝ)) = L₀ := by
          ext x
          simp [L]
        rwa [hL0]
      | succ k ih =>
        have hkM : k ≤ M := Nat.le_of_succ_le hk
        let s : ℝ := (k : ℝ) / (M : ℝ)
        let t : ℝ := ((k + 1 : ℕ) : ℝ) / (M : ℝ)
        have hs0 : 0 ≤ s := by positivity
        have hs1 : s ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hkM)
        have hs_surj : Function.Surjective (L s) := ih hkM
        have hL_eq : L t = L s + ((t - s : ℝ) : 𝕜) • (L₁ - L₀) := by
          ext x
          simp only [L, add_apply, smul_apply, sub_apply, map_sub]
          module
        have hts : t - s = 1 / (M : ℝ) := by
          simp only [s, t, Nat.cast_add, Nat.cast_one]
          ring
        have hnorm_diff : ‖((t - s : ℝ) : 𝕜) • (L₁ - L₀)‖ = (1 / (M : ℝ)) * ‖L₁ - L₀‖ := by
          rw [norm_smul, RCLike.norm_ofReal, hts, abs_of_pos (one_div_pos.mpr hM_pos)]
        have hC_mul : C * ‖((t - s : ℝ) : 𝕜) • (L₁ - L₀)‖ < 1 := by
          rw [hnorm_diff]
          have hM_lt : (1 : ℝ) / (M : ℝ) < δ := by
            simpa [M, Nat.cast_add, Nat.cast_one] using hN
          have h1 : C * ((1 / (M : ℝ)) * ‖L₁ - L₀‖) ≤ C * (δ * ‖L₁ - L₀‖) := by gcongr
          have h2 : C * (δ * ‖L₁ - L₀‖) < C * (δ * (‖L₁ - L₀‖ + 1)) := by
            gcongr
            linarith
          have h3 : C * (δ * (‖L₁ - L₀‖ + 1)) = 1 / 2 := by
            have hC0 : C ≠ 0 := hC.ne'
            have hnorm1 : ‖L₁ - L₀‖ + 1 ≠ 0 := by positivity
            simp only [δ]
            field_simp [hC0, hnorm1]
          linarith
        have hs_bound : ∀ x : E, ‖x‖ ≤ C * ‖L s x‖ :=
          fun x => hbound s ⟨hs0, hs1⟩ x
        rw [hL_eq]
        exact surjective_add_of_norm_mul_lt_one (L s) (((t - s : ℝ) : 𝕜) • (L₁ - L₀))
          hs_surj hC.le hs_bound hC_mul
    have h1 : L ((M : ℝ) / (M : ℝ)) = L₁ := by
      ext x
      simp [L]
    exact h1 ▸ hstep M le_rfl

/-- **The method of continuity** (Gilbarg–Trudinger, Theorem 5.2). Let `E` be a Banach space,
`F` a normed space over `𝕜` (`RCLike 𝕜`), and `L₀ L₁ : E →L[𝕜] F`. If there exists `C : ℝ` such
that `‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁) x‖` for all `t ∈ [0, 1]` and `x : E`, then
`L₀` is surjective if and only if `L₁` is surjective. Neither `CompleteSpace F` nor `0 ≤ C` is
required (on `Subsingleton E`, surjectivity of both reduces to `0 = y`). -/
theorem method_of_continuity_surjective_iff {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L₀ L₁ : E →L[𝕜] F) {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁) x‖) :
    Function.Surjective L₀ ↔ Function.Surjective L₁ := by
  refine ⟨surjective_one_of_surjective_zero L₀ L₁ hbound, ?_⟩
  refine surjective_one_of_surjective_zero (C := C) L₁ L₀ fun t ht x => ?_
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have h_eq : ((1 - (t : 𝕜)) • L₁ + (t : 𝕜) • L₀) x =
      ((1 - ((1 - t : ℝ) : 𝕜)) • L₀ + ((1 - t : ℝ) : 𝕜) • L₁) x := by
    simp only [add_apply, smul_apply, map_sub, map_one]
    module
  rw [h_eq]
  exact hbound (1 - t) ht' x

/-- **The method of continuity** phrased using `AffineMap.lineMap`. -/
theorem method_of_continuity_surjective_iff_lineMap {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L₀ L₁ : E →L[𝕜] F) {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ (t : 𝕜) x‖) :
    Function.Surjective L₀ ↔ Function.Surjective L₁ := by
  refine method_of_continuity_surjective_iff (C := C) L₀ L₁ fun t ht x => ?_
  simpa only [AffineMap.lineMap_apply_module] using hbound t ht x

/-- **Method of continuity (continuous linear equivalence form from surjectivity of `L₀`).**
If `E` is a Banach space, `F` is a normed space over `𝕜` (`RCLike 𝕜`), `L₀` is surjective,
`0 ≤ C`, and `‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁) x‖` for all `t ∈ [0, 1]` and
`x : E`, then `L₁` induces a continuous linear equivalence `e : E ≃L[𝕜] F` with
`‖(e.symm : F →L[𝕜] E)‖ ≤ C`. -/
theorem method_of_continuity_equiv_of_surjective {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L₀ L₁ : E →L[𝕜] F) (hsurj : Function.Surjective L₀) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁) x‖) :
    ∃ e : E ≃L[𝕜] F, (e : E →L[𝕜] F) = L₁ ∧ ‖(e.symm : F →L[𝕜] E)‖ ≤ C := by
  have hsurj₁ : Function.Surjective L₁ :=
    (method_of_continuity_surjective_iff L₀ L₁ hbound).mp hsurj
  have hbound₁ : ∀ x : E, ‖x‖ ≤ C * ‖L₁ x‖ := fun x => by
    simpa using hbound 1 ⟨zero_le_one, le_rfl⟩ x
  exact continuousLinearEquiv_of_surjective_of_norm_le L₁ hsurj₁ hC hbound₁

/-- **Method of continuity for Cauchy problems.** Under the a priori bound
`‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • (L₀ : E →L[𝕜] F) + (t : 𝕜) • L₁) x‖` (`0 ≤ C`) for all
`t ∈ [0, 1]`, if `L₀ : E ≃L[𝕜] F` is a continuous linear equivalence, then `L₁` induces a
continuous linear equivalence `e : E ≃L[𝕜] F` with `‖(e.symm : F →L[𝕜] E)‖ ≤ C`. -/
theorem method_of_continuity_equiv {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L₀ : E ≃L[𝕜] F) (L₁ : E →L[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((1 - (t : 𝕜)) • (L₀ : E →L[𝕜] F) + (t : 𝕜) • L₁) x‖) :
    ∃ e : E ≃L[𝕜] F, (e : E →L[𝕜] F) = L₁ ∧ ‖(e.symm : F →L[𝕜] E)‖ ≤ C :=
  method_of_continuity_equiv_of_surjective (L₀ : E →L[𝕜] F) L₁ (EquivLike.surjective L₀)
    hC hbound

end AnalysisBase.FunctionalAnalysis
