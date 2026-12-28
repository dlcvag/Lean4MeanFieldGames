/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Conjugates of powers and half-line costs

Source: Ekeland–Temam, I §4, pp. 17–20, and Proposition I.5.1, p. 21.
The uniform growth estimates and half-line threshold are derived consequences, used in
Gomes–Ricciardi (2026), lines 608–659 of `final_version.tex`.
-/

open Set

namespace AnalysisBase.Convex

/-- The norm power and the dual norm power are Fenchel conjugates. -/
theorem conjugate_norm_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : 1 < r) (p : StrongDual ℝ E) :
    conjugate (fun x : E => ((‖x‖ ^ r / r : ℝ) : EReal)) p =
      ((‖p‖ ^ (r / (r - 1)) / (r / (r - 1)) : ℝ) : EReal) := by
  let q := r / (r - 1)
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hpq : r.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hr).2 rfl
  let B := conjugate (fun x : E => ((‖x‖ ^ r / r : ℝ) : EReal)) p
  have hupper : B ≤ ((‖p‖ ^ q / q : ℝ) : EReal) := by
    apply iSup_le
    intro x
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hy := Real.young_inequality_of_nonneg (norm_nonneg x) (norm_nonneg p) hpq
    have hpx : p x ≤ ‖p‖ * ‖x‖ := (le_abs_self _).trans (p.le_opNorm x)
    nlinarith
  have hzero : (0 : EReal) ≤ B := by
    have h := le_iSup (fun x : E => (p x : EReal) - (‖x‖ ^ r / r : ℝ)) (0 : E)
    simpa [B, conjugate, Real.zero_rpow hr0.ne'] using h
  have htop : B ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper
  have hbot : B ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hzero
  have hB : (B.toReal : EReal) = B := EReal.coe_toReal htop hbot
  have hb0 : 0 ≤ B.toReal := by
    exact_mod_cast (hB ▸ hzero : (0 : EReal) ≤ (B.toReal : EReal))
  have hbound (x : E) : p x - ‖x‖ ^ r / r ≤ B.toReal := by
    have h := le_iSup (fun y : E => (p y : EReal) - (‖y‖ ^ r / r : ℝ)) x
    change (p x : EReal) - (‖x‖ ^ r / r : ℝ) ≤ B at h
    rw [← hB, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    exact h
  let t := ‖p‖ ^ (q / r)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg p) _
  have htpow : t ^ r = ‖p‖ ^ q := by
    dsimp [t]
    rw [← Real.rpow_mul (norm_nonneg p), div_mul_cancel₀ _ hr0.ne']
  have heq : t * ‖p‖ = t ^ r / r + ‖p‖ ^ q / q :=
    (Real.young_inequality_eq_iff_of_nonneg ht0 (norm_nonneg p) hpq).2 htpow
  have hop : ‖t • p‖ ≤ B.toReal + t ^ r / r := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hpos := hbound (t • x)
    have hneg := hbound (-(t • x))
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hx, mul_one,
      map_smul, smul_eq_mul, map_neg, norm_neg] at hpos hneg
    change |t * p x| ≤ B.toReal + t ^ r / r
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlower : ‖p‖ ^ q / q ≤ B.toReal := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hop
    linarith
  apply le_antisymm hupper
  rw [← hB, EReal.coe_le_coe_iff]
  exact hlower


private lemma iSup_affine_coe {X : Type*} (f : X → ℝ) (a b v : ℝ)
    (ha : 0 < a) (hv : (⨆ x, (f x : EReal)) = (v : EReal)) :
    (⨆ x, ((a * f x + b : ℝ) : EReal)) = ((a * v + b : ℝ) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    apply EReal.coe_le_coe_iff.mpr
    have hx : f x ≤ v := EReal.coe_le_coe_iff.mp (hv ▸ le_iSup (fun x => (f x : EReal)) x)
    nlinarith [mul_le_mul_of_nonneg_left hx ha.le]
  · by_contra h
    obtain ⟨y, hy, hyv⟩ := EReal.exists_between_coe_real (lt_of_not_ge h)
    have hyv' : y < a * v + b := EReal.coe_lt_coe_iff.mp hyv
    have hsmall : (((y - b) / a : ℝ) : EReal) < ⨆ x, (f x : EReal) := by
      rw [hv, EReal.coe_lt_coe_iff]
      apply (div_lt_iff₀ ha).mpr
      nlinarith
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp hsmall
    have hx' : (y - b) / a < f x := EReal.coe_lt_coe_iff.mp hx
    have hyx : a * f x + b ≤ y := EReal.coe_le_coe_iff.mp
      ((le_iSup (fun x => ((a * f x + b : ℝ) : EReal)) x).trans hy.le)
    have := (div_lt_iff₀ ha).mp hx'
    nlinarith

private lemma conjugate_weighted_power {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r a b : ℝ) (hr : 1 < r) (ha : 0 < a)
    (p : StrongDual ℝ E) :
    conjugate (fun x : E => ((a * (‖x‖ ^ r / r) + b : ℝ) : EReal)) p =
      ((a * (a⁻¹ ^ (r / (r - 1)) / (r / (r - 1))) *
        ‖p‖ ^ (r / (r - 1)) - b : ℝ) : EReal) := by
  have hn := conjugate_norm_rpow r hr (a⁻¹ • p)
  simp only [conjugate, ← EReal.coe_sub] at hn ⊢
  have h := iSup_affine_coe (fun x : E => (a⁻¹ • p) x - ‖x‖ ^ r / r)
    a (-b) (‖a⁻¹ • p‖ ^ (r / (r - 1)) / (r / (r - 1))) ha hn
  have heq : (fun x : E => p x - (a * (‖x‖ ^ r / r) + b)) =
      (fun x : E => a * ((a⁻¹ • p) x - ‖x‖ ^ r / r) + -b) := by
    funext x
    simp only [smul_apply, smul_eq_mul]
    field_simp
    ring
  calc
    _ = ⨆ x : E, ((a * ((a⁻¹ • p) x - ‖x‖ ^ r / r) + -b : ℝ) : EReal) := by
      congr 1
      funext x
      exact congrArg (fun y : ℝ => (y : EReal)) (congrFun heq x)
    _ = _ := h
    _ = _ := by
      congr 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
        Real.mul_rpow (inv_nonneg.mpr ha.le) (norm_nonneg p)]
      ring

/-- Uniform two-sided power growth transfers to the conjugate exponent. -/
theorem conjugate_power_bounds {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Z → E → ℝ) (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hbound : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x ∧
      H z x ≤ C * (‖x‖ ^ r + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z (p : StrongDual ℝ E),
      ((K⁻¹ * ‖p‖ ^ (r / (r - 1)) - K : ℝ) : EReal) ≤
        conjugate (fun x => (H z x : EReal)) p ∧
      conjugate (fun x => (H z x : EReal)) p ≤
        ((K * (‖p‖ ^ (r / (r - 1)) + 1) : ℝ) : EReal) := by
  have hr0 : 0 < r := by linarith
  have hq : 0 < r / (r - 1) := div_pos hr0 (by linarith)
  let L := (C * r) * ((C * r)⁻¹ ^ (r / (r - 1)) / (r / (r - 1)))
  let U := (C⁻¹ * r) * ((C⁻¹ * r)⁻¹ ^ (r / (r - 1)) / (r / (r - 1)))
  have hL : 0 < L := mul_pos (mul_pos hC hr0)
    (div_pos (Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hC hr0)) _) hq)
  have hU : 0 < U := mul_pos (mul_pos (inv_pos.mpr hC) hr0)
    (div_pos (Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos (inv_pos.mpr hC) hr0)) _) hq)
  let K := 1 + C + U + L⁻¹
  have hKi : 0 < L⁻¹ := inv_pos.mpr hL
  have hK : 0 < K := by dsimp [K]; positivity
  have hKC : C ≤ K := by dsimp [K]; linarith
  have hKU : U ≤ K := by dsimp [K]; linarith
  have hKL : K⁻¹ ≤ L := by
    have hLK : L⁻¹ ≤ K := by dsimp [K]; linarith
    have h := (inv_le_inv₀ hK hKi).mpr hLK
    simpa using h
  refine ⟨K, hK, fun z p => ?_⟩
  have hlower : ((L * ‖p‖ ^ (r / (r - 1)) - C : ℝ) : EReal) ≤
      conjugate (fun x => (H z x : EReal)) p := by
    rw [← conjugate_weighted_power r (C * r) C hr (mul_pos hC hr0) p]
    apply iSup_mono
    intro x
    apply EReal.sub_le_sub le_rfl
    apply EReal.coe_le_coe_iff.mpr
    have hx := (hbound z x).2
    have heq : C * r * (‖x‖ ^ r / r) + C = C * (‖x‖ ^ r + 1) := by
      field_simp <;> ring
    rwa [heq]
  have hupper : conjugate (fun x => (H z x : EReal)) p ≤
      ((U * ‖p‖ ^ (r / (r - 1)) + C : ℝ) : EReal) := by
    have heq : U * ‖p‖ ^ (r / (r - 1)) + C =
        U * ‖p‖ ^ (r / (r - 1)) - -C := by ring
    rw [heq, ← conjugate_weighted_power r (C⁻¹ * r) (-C) hr
      (mul_pos (inv_pos.mpr hC) hr0) p]
    apply iSup_mono
    intro x
    apply EReal.sub_le_sub le_rfl
    apply EReal.coe_le_coe_iff.mpr
    have hx := (hbound z x).1
    have heq : C⁻¹ * r * (‖x‖ ^ r / r) + -C = C⁻¹ * ‖x‖ ^ r - C := by
      field_simp <;> ring
    rwa [heq]
  constructor
  · apply le_trans _ hlower
    apply EReal.coe_le_coe_iff.mpr
    have ht := Real.rpow_nonneg (norm_nonneg p) (r / (r - 1))
    nlinarith [mul_le_mul_of_nonneg_right hKL ht]
  · apply le_trans hupper
    apply EReal.coe_le_coe_iff.mpr
    have ht := Real.rpow_nonneg (norm_nonneg p) (r / (r - 1))
    nlinarith [mul_le_mul_of_nonneg_right hKU ht]

private lemma halfLine_conjugate_mono (F : ℝ → ℝ) :
    Monotone (fun s : ℝ => conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ)) := by
  intro s t hst
  apply iSup_mono
  intro m
  by_cases hm : 0 ≤ m
  · simp only [ite_eq_left hm, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hst hm) _
  · simp [hm]

private lemma halfLine_conjugate_nonneg (F : ℝ → ℝ) (hzero : F 0 = 0) (s : ℝ) :
    0 ≤ conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ) := by
  have h := le_iSup (fun m : ℝ =>
    ((s • ContinuousLinearMap.id ℝ ℝ) m : EReal) -
      (if 0 ≤ m then (F m : EReal) else ⊤)) 0
  simpa [conjugate, hzero] using h

/-- The half-line conjugate is monotone and vanishes below a supporting slope at zero. -/
theorem conjugate_halfLine_threshold (F : ℝ → ℝ) (a : ℝ) (hzero : F 0 = 0)
    (hsupport : ∀ m, 0 ≤ m → a * m ≤ F m) :
    Monotone (fun s : ℝ => conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ)) ∧
    ∀ s, s ≤ a →
      conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ) = 0 := by
  refine ⟨halfLine_conjugate_mono F, ?_⟩
  intro s hs
  apply le_antisymm _ (halfLine_conjugate_nonneg F hzero s)
  apply iSup_le
  intro m
  by_cases hm : 0 ≤ m
  · simp only [ite_eq_left hm, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, ← EReal.coe_sub]
    exact_mod_cast (sub_nonpos.mpr ((mul_le_mul_of_nonneg_right hs hm).trans (hsupport m hm)))
  · simp [hm]

private lemma halfLine_conjugate_eq_abs (F : ℝ → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ) =
    conjugate (fun m => (F |m| : EReal)) (s • ContinuousLinearMap.id ℝ ℝ) := by
  apply le_antisymm
  · apply iSup_le
    intro m
    by_cases hm : 0 ≤ m
    · simpa only [conjugate, ite_eq_left hm, abs_of_nonneg hm] using
        (le_iSup (fun m : ℝ =>
          ((s • ContinuousLinearMap.id ℝ ℝ) m : EReal) - (F |m| : EReal)) m)
    · simp [hm]
  · apply iSup_le
    intro m
    calc
      ((s • ContinuousLinearMap.id ℝ ℝ) m : EReal) - (F |m| : EReal) ≤
          ((s • ContinuousLinearMap.id ℝ ℝ) |m| : EReal) - (F |m| : EReal) := by
        simp only [smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left (le_abs_self m) hs) _
      _ ≤ _ := by
        simpa only [conjugate, ite_eq_left (abs_nonneg m)] using
          (le_iSup (fun m : ℝ =>
            ((s • ContinuousLinearMap.id ℝ ℝ) m : EReal) -
              (if 0 ≤ m then (F m : EReal) else ⊤)) |m|)


/-- Positive-part growth is the correct global estimate for a half-line conjugate. -/
theorem conjugate_halfLine_power_bounds {Z : Type*} (F : Z → ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hzero : ∀ z, F z 0 = 0)
    (hbound : ∀ z m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m ∧
      F z m ≤ C * (m ^ q + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z s,
      ((K⁻¹ * (max s 0) ^ (q / (q - 1)) - K : ℝ) : EReal) ≤
        conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) ∧
      conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) ≤
        ((K * ((max s 0) ^ (q / (q - 1)) + 1) : ℝ) : EReal) := by
  obtain ⟨K, hK, hbounds⟩ := conjugate_power_bounds (fun z m => F z |m|) q C hq hC
    (fun z m => by simpa only [Real.norm_eq_abs] using hbound z |m| (abs_nonneg m))
  refine ⟨K, hK, ?_⟩
  intro z s
  by_cases hs : 0 ≤ s
  · simpa only [max_eq_left hs, ← halfLine_conjugate_eq_abs (F z) s hs,
      norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_nonneg hs]
      using hbounds z (s • ContinuousLinearMap.id ℝ ℝ)
  · have hs0 : s ≤ 0 := le_of_lt (lt_of_not_ge hs)
    have hq' : q / (q - 1) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
    simp only [max_eq_right hs0, Real.zero_rpow hq', mul_zero, zero_sub,
      zero_add, mul_one]
    constructor
    · calc
        ((-K : ℝ) : EReal) ≤ 0 := by exact_mod_cast (neg_nonpos.mpr hK.le)
        _ ≤ _ := halfLine_conjugate_nonneg (F z) (hzero z) s
    · calc
        _ ≤ conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
            ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
          halfLine_conjugate_mono (F z) hs0
        _ ≤ (K : EReal) := by
          have h := (hbounds z ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).2
          rw [halfLine_conjugate_eq_abs (F z) 0 le_rfl]
          simpa only [zero_smul, norm_zero, Real.zero_rpow hq', zero_add, mul_one] using h

end AnalysisBase.Convex
