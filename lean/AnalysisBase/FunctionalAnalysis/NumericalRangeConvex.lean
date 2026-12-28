/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.NumericalRange

/-!
# Convexity of the Numerical Range (Toeplitz–Hausdorff Theorem)

Following Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Section 11.4, Proposition 11.33, last clause (p. 368), for `T ∈ L(H)` on a complex inner
product space `H`:

* `AnalysisBase.FunctionalAnalysis.convex_numericalRange`: `Convex ℝ (numericalRange T)`, where
  `numericalRange T = {z | ∃ u : H, ‖u‖ = 1 ∧ ⟪u, T u⟫_ℂ = z}`.

Brezis cites Halmos (*A Hilbert Space Problem Book*) for the proof. Given two distinct values
`z₀ = ⟪f, T f⟫_ℂ` and `z₁ = ⟪g, T g⟫_ℂ` in `W(T)` with `‖f‖ = ‖g‖ = 1`, the affine rescaling
`S = (z₁ - z₀)⁻¹ • (T - z₀ • 1)` satisfies `⟪f, S f⟫_ℂ = 0` and `⟪g, S g⟫_ℂ = 1`. Replacing `g`
by `ω • g` for an explicit unit complex scalar `ω` makes `⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ` real, so
that `t ↦ ⟪h_t, S h_t⟫_ℂ / ‖h_t‖²` along `h_t = (1 - t) • f + t • g'` is real-valued and
continuous on `[0, 1]` from `0` to `1`, and the intermediate value theorem covers `[0, 1]`.
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- For any `α, β ∈ ℂ`, there exists a unit complex number `ω` (`‖ω‖ = 1`) such that
`ω * α + conj(ω) * β` has zero imaginary part. -/
private theorem exists_unit_complex_im_eq_zero (α β : ℂ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (ω * α + starRingEnd ℂ ω * β).im = 0 := by
  let A : ℝ := α.im + β.im
  let B : ℝ := α.re - β.re
  by_cases hAB : A ^ 2 + B ^ 2 = 0
  · have hA : A = 0 := by nlinarith
    refine ⟨1, norm_one, ?_⟩
    simp only [one_mul, map_one, Complex.add_im]
    exact hA
  · have hpos : 0 < A ^ 2 + B ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hAB)
    let R : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hpos
    have hR_ne : R ≠ 0 := hR_pos.ne'
    have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hpos.le
    let ω : ℂ := ⟨-B / R, A / R⟩
    refine ⟨ω, ?_, ?_⟩
    · have hnorm_sq : ‖ω‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
        calc
          -B / R * (-B / R) + A / R * (A / R) = (A ^ 2 + B ^ 2) / R ^ 2 := by ring
          _ = R ^ 2 / R ^ 2 := by rw [hR_sq]
          _ = 1 := div_self (pow_ne_zero 2 hR_ne)
      nlinarith [norm_nonneg ω]
    · simp only [ω, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      have hid :
          (-B / R) * α.im + (A / R) * α.re + ((-B / R) * β.im + -(A / R) * β.re) =
            (-B * A + A * B) / R := by
        simp only [A, B]
        ring
      rw [hid]
      ring

/-- Core reduction of Toeplitz–Hausdorff: if unit vectors `f, g` satisfy `⟪f, S f⟫_ℂ = 0` and
`⟪g, S g⟫_ℂ = 1`, then `(r : ℂ) ∈ numericalRange S` for every `r ∈ [0, 1]`. -/
private theorem coe_mem_numericalRange_of_zero_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : H →L[ℂ] H) {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hfS : ⟪f, S f⟫_ℂ = 0) (hgS : ⟪g, S g⟫_ℂ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r : ℂ) ∈ numericalRange S := by
  obtain ⟨ω, hω_norm, hω_im⟩ := exists_unit_complex_im_eq_zero ⟪f, S g⟫_ℂ ⟪g, S f⟫_ℂ
  let g' : H := ω • g
  have hg'_norm : ‖g'‖ = 1 := by rw [norm_smul, hω_norm, hg, one_mul]
  have hg'S : ⟪g', S g'⟫_ℂ = 1 := by
    have hω_conj : starRingEnd ℂ ω * ω = 1 := by
      rw [Complex.conj_mul', hω_norm]
      norm_num
    calc
      ⟪g', S g'⟫_ℂ = ⟪ω • g, ω • S g⟫_ℂ := by simp [g']
      _ = (starRingEnd ℂ ω * ω) * ⟪g, S g⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right, mul_assoc]
      _ = 1 := by rw [hω_conj, hgS, one_mul]
  have hcross_im : (⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ).im = 0 := by
    have hc : ⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ = ω * ⟪f, S g⟫_ℂ + starRingEnd ℂ ω * ⟪g, S f⟫_ℂ := by
      have hg'_def : g' = ω • g := rfl
      rw [hg'_def, map_smul, inner_smul_right, inner_smul_left]
    rw [hc]
    exact hω_im
  let h : ℝ → H := fun t => (1 - t) • f + t • g'
  have hh_ne : ∀ t : ℝ, h t ≠ 0 := by
    intro t ht0
    by_cases ht : t = 0
    · subst ht
      simp only [h, sub_zero, one_smul, zero_smul, add_zero] at ht0
      rw [ht0, norm_zero] at hf
      norm_num at hf
    · have hg'_eq : g' = (-(1 - t) / t) • f := by
        have h1 : t • g' = -((1 - t) • f) := eq_neg_of_add_eq_zero_right ht0
        calc
          g' = t⁻¹ • (t • g') := by rw [inv_smul_smul₀ ht]
          _ = t⁻¹ • (-((1 - t) • f)) := by rw [h1]
          _ = (-(1 - t) / t) • f := by
              rw [smul_neg, smul_smul, ← neg_smul]
              congr 1
              ring
      have hzero : ⟪g', S g'⟫_ℂ = 0 := by
        have hsmul : (-(1 - t) / t) • f = (((-(1 - t) / t : ℝ) : ℂ)) • f :=
          RCLike.real_smul_eq_coe_smul (K := ℂ) (-(1 - t) / t) f
        rw [hg'_eq, hsmul, map_smul, inner_smul_left, inner_smul_right, hfS, mul_zero, mul_zero]
      rw [hg'S] at hzero
      exact one_ne_zero hzero
  have h_quad : ∀ t : ℝ,
      ⟪h t, S (h t)⟫_ℂ =
        (((t ^ 2 + t * (1 - t) * (⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ).re : ℝ)) : ℂ) := by
    intro t
    have hcross_eq : ⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ = (((⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hcross_im
    have hh_def : h t = ((1 - t : ℝ) : ℂ) • f + (t : ℂ) • g' := by
      change (1 - t) • f + t • g' = ((1 - t : ℝ) : ℂ) • f + (t : ℂ) • g'
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (1 - t) f,
        RCLike.real_smul_eq_coe_smul (K := ℂ) t g']
      rfl
    rw [hh_def, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hfS, hg'S]
    trans (t : ℂ) ^ 2 + (t : ℂ) * ((1 - t : ℝ) : ℂ) * (⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ)
    · ring
    · rw [hcross_eq, Complex.ofReal_re]
      push_cast
      ring
  let Φ : ℝ → ℝ := fun t => (t ^ 2 + t * (1 - t) * (⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ).re) / ‖h t‖ ^ 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := by
    have hh_cont : Continuous h := by
      refine Continuous.add ?_ ?_
      · exact (continuous_const.sub continuous_id).smul continuous_const
      · exact continuous_id.smul continuous_const
    have hnum : Continuous fun t : ℝ =>
        t ^ 2 + t * (1 - t) * (⟪f, S g'⟫_ℂ + ⟪g', S f⟫_ℂ).re := by continuity
    have hden : Continuous fun t : ℝ => ‖h t‖ ^ 2 := (hh_cont.norm).pow 2
    exact (hnum.div hden fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hh_ne t))).continuousOn
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ1 : Φ 1 = 1 := by simp [Φ, h, hg'_norm]
  have hmem : r ∈ Φ '' Set.Icc 0 1 := by
    have hsub : Set.Icc (Φ 0) (Φ 1) ⊆ Φ '' Set.Icc 0 1 :=
      intermediate_value_Icc zero_le_one hΦ_cont
    rw [hΦ0, hΦ1] at hsub
    exact hsub ⟨hr0, hr1⟩
  rcases hmem with ⟨t, _, hΦt⟩
  have hhn_pos : 0 < ‖h t‖ := norm_pos_iff.mpr (hh_ne t)
  have hhn_ne : ‖h t‖ ≠ 0 := hhn_pos.ne'
  let u : H := ((‖h t‖⁻¹ : ℝ) : ℂ) • h t
  refine ⟨u, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hhn_pos.le),
      inv_mul_cancel₀ hhn_ne]
  · calc
      ⟪u, S u⟫_ℂ =
          (((‖h t‖⁻¹ : ℝ) : ℂ) * ((‖h t‖⁻¹ : ℝ) : ℂ)) * ⟪h t, S (h t)⟫_ℂ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]
      _ = ((Φ t : ℝ) : ℂ) := by
        rw [h_quad t]
        simp only [Φ]
        push_cast
        have hhn_c : (‖h t‖ : ℂ) ≠ 0 := by exact_mod_cast hhn_ne
        field_simp [hhn_c]
      _ = (r : ℂ) := by rw [hΦt]

/-- **Toeplitz–Hausdorff theorem** (Brezis, Proposition 11.33, last clause, p. 368): for any
bounded linear operator `T ∈ L(H)` on a complex inner product space `H`, the numerical range
`W(T) = {(Tu, u) ; ‖u‖ = 1}` (`numericalRange T`) is convex over `ℝ`.

Brezis states this for a complex Hilbert space `H`; completeness of `H` is not needed in the
proof and is omitted, matching the generality of `numericalRange` in `NumericalRange.lean`. -/
theorem convex_numericalRange {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Convex ℝ (numericalRange T) := by
  rintro z₀ ⟨f, hf, rfl⟩ z₁ ⟨g, hg, rfl⟩ a b ha hb hab
  set w₀ : ℂ := ⟪f, T f⟫_ℂ
  set w₁ : ℂ := ⟪g, T g⟫_ℂ
  by_cases hw : w₁ = w₀
  · rw [hw]
    have hcomb : a • w₀ + b • w₀ = w₀ := by
      rw [← add_smul, hab, one_smul]
    rw [hcomb]
    exact ⟨f, hf, rfl⟩
  · have hsub_ne : w₁ - w₀ ≠ 0 := sub_ne_zero.mpr hw
    let S : H →L[ℂ] H := (w₁ - w₀)⁻¹ • (T - w₀ • (1 : H →L[ℂ] H))
    have hunit_inner : ∀ u : H, ‖u‖ = 1 →
        ⟪u, T u⟫_ℂ = w₀ + (w₁ - w₀) * ⟪u, S u⟫_ℂ := by
      intro u hu
      have huu : ⟪u, u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu]
        simp
      have hSu : ⟪u, S u⟫_ℂ = (w₁ - w₀)⁻¹ * (⟪u, T u⟫_ℂ - w₀) := by
        simp only [S, smul_apply, sub_apply, one_apply_eq_self, inner_smul_right, inner_sub_right,
          huu, mul_one]
      rw [hSu, mul_inv_cancel_left₀ hsub_ne]
      ring
    have hfS : ⟪f, S f⟫_ℂ = 0 := by
      simp only [S, smul_apply, sub_apply, one_apply_eq_self, inner_smul_right, inner_sub_right]
      have hff : ⟪f, f⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf]; simp
      rw [hff, mul_one]
      change (w₁ - w₀)⁻¹ * (w₀ - w₀) = 0
      simp
    have hgS : ⟪g, S g⟫_ℂ = 1 := by
      simp only [S, smul_apply, sub_apply, one_apply_eq_self, inner_smul_right, inner_sub_right]
      have hgg : ⟪g, g⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; simp
      rw [hgg, mul_one]
      change (w₁ - w₀)⁻¹ * (w₁ - w₀) = 1
      exact inv_mul_cancel₀ hsub_ne
    have hb_le : b ≤ 1 := by linarith
    obtain ⟨u, hu_norm, huS⟩ := coe_mem_numericalRange_of_zero_one S hf hg hfS hgS hb hb_le
    refine ⟨u, hu_norm, ?_⟩
    rw [hunit_inner u hu_norm, huS]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

end AnalysisBase.FunctionalAnalysis
