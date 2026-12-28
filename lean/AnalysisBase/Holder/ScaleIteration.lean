/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.ScaleIteration

/-!
# Iteration lemmas across scales

Abstract real-variable iteration lemmas used in Campanato and blow-up regularity arguments:

* **Good radii:** `exists_good_radii_from`, `exists_good_radii`, and
  `exists_good_radii_pos_antitone` build an inductive sequence of radii `R l` staying inside `Good`
  and shrinking by factors in `[θ, lam]` at every step where `Cont (R l)` holds.
* **Finite-scale decay implies power decay:** `power_decay_of_finite_scale_decay`,
  `power_decay_of_finite_scale_decay_on`, `exists_power_decay_of_finite_scale_decay`, and
  `power_decay_of_single_scale_decay` show that a monotone nonnegative function `φ` satisfying at
  every scale `s` a decay `φ (θ ^ ℓ * s) ≤ θ ^ (ℓ * σ) * φ s` for some `ℓ ∈ {1, …, N}` obeys
  `φ ρ ≤ θ ^ (-N * σ) * (ρ / r) ^ σ * φ r` for `0 < ρ ≤ r`.
* **Campanato iteration (`giaquinta2013introduction`, Lemma 5.13):** re-exported via
  `AnalysisBase.Interface.ScaleIteration` as `AnalysisBase.Holder.campanato_iteration` and
  `AnalysisBase.Holder.campanato_iteration_general`.

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open Set

namespace AnalysisBase.Holder

section GoodRadii

/-- **Sequence of good radii from an arbitrary start `R₀`.** If `Good R₀` holds and every `r`
satisfying `Good r` and `Cont r` admits `r'` with `Good r'` and `θ * r ≤ r' ≤ lam * r`, then
there exists `R : ℕ → ℝ` with `R 0 = R₀`, `Good (R l)` for all `l`, `θ * R l ≤ R (l + 1) ≤
lam * R l` whenever `Cont (R l)` holds, and `R (l + 1) = R l` otherwise. -/
theorem exists_good_radii_from {Good Cont : ℝ → Prop} {R₀ θ lam : ℝ}
    (hR₀ : Good R₀)
    (hstep : ∀ r, Good r → Cont r → ∃ r', Good r' ∧ θ * r ≤ r' ∧ r' ≤ lam * r) :
    ∃ R : ℕ → ℝ, R 0 = R₀ ∧ (∀ l, Good (R l)) ∧
      (∀ l, Cont (R l) → θ * R l ≤ R (l + 1) ∧ R (l + 1) ≤ lam * R l) ∧
      (∀ l, ¬ Cont (R l) → R (l + 1) = R l) := by
  classical
  let step : { r : ℝ // Good r } → { r : ℝ // Good r } := fun cur =>
    if h : Cont cur.1 then
      ⟨(hstep cur.1 cur.2 h).choose, (hstep cur.1 cur.2 h).choose_spec.1⟩
    else cur
  let seq : ℕ → { r : ℝ // Good r } := fun l => Nat.rec ⟨R₀, hR₀⟩ (fun _ cur => step cur) l
  refine ⟨fun l => (seq l).1, rfl, fun l => (seq l).2, fun l hl => ?_, fun l hl => ?_⟩
  · have hspec := (hstep (seq l).1 (seq l).2 hl).choose_spec.2
    change θ * (seq l).1 ≤ (step (seq l)).1 ∧ (step (seq l)).1 ≤ lam * (seq l).1
    simpa only [step, dite_eq_left hl] using hspec
  · change (step (seq l)).1 = (seq l).1
    simp only [step, dite_eq_right hl]

/-- **Sequence of good radii starting at `1`.** Specialization of `exists_good_radii_from`
with `R 0 = 1`. -/
theorem exists_good_radii {Good Cont : ℝ → Prop} {θ lam : ℝ}
    (h1 : Good 1)
    (hstep : ∀ r, Good r → Cont r → ∃ r', Good r' ∧ θ * r ≤ r' ∧ r' ≤ lam * r) :
    ∃ R : ℕ → ℝ, R 0 = 1 ∧ (∀ l, Good (R l)) ∧
      (∀ l, Cont (R l) → θ * R l ≤ R (l + 1) ∧ R (l + 1) ≤ lam * R l) ∧
      (∀ l, ¬ Cont (R l) → R (l + 1) = R l) :=
  exists_good_radii_from h1 hstep

/-- **Positive antitone sequence of good radii.** When `0 < R₀`, `0 < θ`, and `lam ≤ 1`, the
sequence produced by `exists_good_radii_from` stays positive, is antitone, and satisfies the
two-sided geometric estimate `θ ^ l * R₀ ≤ R l ≤ lam ^ l * R₀` when `Cont` holds at every step. -/
theorem exists_good_radii_pos_antitone {Good Cont : ℝ → Prop} {R₀ θ lam : ℝ}
    (hR₀_pos : 0 < R₀) (hθ : 0 < θ) (hlam : lam ≤ 1) (hR₀ : Good R₀)
    (hstep : ∀ r, Good r → Cont r → ∃ r', Good r' ∧ θ * r ≤ r' ∧ r' ≤ lam * r) :
    ∃ R : ℕ → ℝ, R 0 = R₀ ∧ (∀ l, Good (R l)) ∧ (∀ l, 0 < R l) ∧ Antitone R ∧
      (∀ l, Cont (R l) → θ * R l ≤ R (l + 1) ∧ R (l + 1) ≤ lam * R l) ∧
      (∀ l, ¬ Cont (R l) → R (l + 1) = R l) ∧
      ((∀ l, Cont (R l)) → ∀ l, θ ^ l * R₀ ≤ R l ∧ R l ≤ lam ^ l * R₀) := by
  obtain ⟨R, h0, hgood, hcont, hstop⟩ := exists_good_radii_from hR₀ hstep
  have hpos : ∀ l, 0 < R l := by
    intro l
    induction l with
    | zero => simpa only [h0] using hR₀_pos
    | succ l ih =>
      by_cases hl : Cont (R l)
      · exact lt_of_lt_of_le (mul_pos hθ ih) (hcont l hl).1
      · rw [hstop l hl]
        exact ih
  have hanti : Antitone R := by
    refine antitone_nat_of_succ_le fun l => ?_
    by_cases hl : Cont (R l)
    · exact (hcont l hl).2.trans (mul_le_of_le_one_left (hpos l).le hlam)
    · rw [hstop l hl]
  refine ⟨R, h0, hgood, hpos, hanti, hcont, hstop, fun hall l => ?_⟩
  induction l with
  | zero => simp only [pow_zero, one_mul, h0, le_refl, and_self]
  | succ l ih =>
    have hθ_nonneg : ∀ k, 0 ≤ θ ^ k := fun k => pow_nonneg hθ.le k
    have hstep_l := hcont l (hall l)
    constructor
    · calc θ ^ (l + 1) * R₀ = θ * (θ ^ l * R₀) := by ring
        _ ≤ θ * R l := mul_le_mul_of_nonneg_left ih.1 hθ.le
        _ ≤ R (l + 1) := hstep_l.1
    · have hθlam : θ ≤ lam := by
        have hstep0 := hcont 0 (hall 0)
        nlinarith [h0 ▸ hR₀_pos]
      have hlam_nonneg : 0 ≤ lam := hθ.le.trans hθlam
      calc R (l + 1) ≤ lam * R l := hstep_l.2
        _ ≤ lam * (lam ^ l * R₀) := mul_le_mul_of_nonneg_left ih.2 hlam_nonneg
        _ = lam ^ (l + 1) * R₀ := by ring

end GoodRadii

section FiniteScaleDecay

/-- **Decay at finitely many scales implies power decay (explicit constant).** Let `θ ∈ (0, 1)`,
`σ ≥ 0`, and `r > 0`. If `φ` is nondecreasing on `(0, r]` with `0 ≤ φ r`, and every `s ∈ (0, r]`
admits `ℓ ∈ {1, …, N}` with `φ (θ ^ ℓ * s) ≤ θ ^ (ℓ * σ) * φ s`, then for every `ρ ∈ (0, r]`,
`φ ρ ≤ θ ^ (-N * σ) * (ρ / r) ^ σ * φ r`. -/
theorem power_decay_of_finite_scale_decay {φ : ℝ → ℝ} {θ σ r : ℝ} {N : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 ≤ σ) (hr : 0 < r)
    (hmono : MonotoneOn φ (Ioc 0 r)) (hφr : 0 ≤ φ r)
    (hstep : ∀ s ∈ Ioc 0 r, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ N ∧
      φ (θ ^ ℓ * s) ≤ θ ^ ((ℓ : ℝ) * σ) * φ s)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ r) :
    φ ρ ≤ θ ^ (-(N : ℝ) * σ) * (ρ / r) ^ σ * φ r := by
  classical
  choose ℓ hℓ1 hℓN hℓdec using hstep
  have hmem : ∀ e : ℕ, θ ^ e * r ∈ Ioc 0 r := fun e =>
    ⟨mul_pos (pow_pos hθ0 e) hr, mul_le_of_le_one_left hr.le (pow_le_one₀ hθ0.le hθ1.le)⟩
  let E : ℕ → ℕ := fun k => Nat.rec 0 (fun _ e => e + ℓ (θ ^ e * r) (hmem e)) k
  have hE_ge : ∀ k, k ≤ E k := by
    intro k
    induction k with
    | zero => simp [E]
    | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.lt_add_of_pos_right (hℓ1 _ (hmem (E k)))))
  have hE_dec : ∀ k : ℕ, φ (θ ^ (E k) * r) ≤ θ ^ ((Nat.cast (E k) : ℝ) * σ) * φ r := by
    intro k
    induction k with
    | zero => simp [E]
    | succ k ih =>
      set m := ℓ (θ ^ (E k) * r) (hmem (E k))
      have hℓ_step := hℓdec (θ ^ (E k) * r) (hmem (E k))
      have hcast : (((E k + m : ℕ) : ℝ) * σ) =
          (Nat.cast m : ℝ) * σ + (Nat.cast (E k) : ℝ) * σ := by
        rw [Nat.cast_add]
        ring
      have hpow_mul : θ ^ E (k + 1) * r = θ ^ m * (θ ^ (E k) * r) := by
        change θ ^ (E k + m) * r = _
        rw [pow_add]
        ring
      calc φ (θ ^ E (k + 1) * r)
          = φ (θ ^ m * (θ ^ (E k) * r)) := by rw [hpow_mul]
        _ ≤ θ ^ ((Nat.cast m : ℝ) * σ) * φ (θ ^ (E k) * r) := hℓ_step
        _ ≤ θ ^ ((Nat.cast m : ℝ) * σ) * (θ ^ ((Nat.cast (E k) : ℝ) * σ) * φ r) :=
            mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg hθ0.le _)
        _ = (θ ^ ((Nat.cast m : ℝ) * σ) * θ ^ ((Nat.cast (E k) : ℝ) * σ)) * φ r := by ring
        _ = θ ^ ((Nat.cast (E (k + 1)) : ℝ) * σ) * φ r := by
            have hE_succ : E (k + 1) = E k + m := rfl
            rw [← Real.rpow_add hθ0, hE_succ, ← hcast]
  have hex : ∃ k : ℕ, θ ^ (E k) * r < ρ := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hρ0 hr) hθ1
    refine ⟨M, ?_⟩
    calc θ ^ (E M) * r ≤ θ ^ M * r :=
          mul_le_mul_of_nonneg_right (pow_right_anti₀ hθ0.le hθ1.le (hE_ge M)) hr.le
      _ < (ρ / r) * r := mul_lt_mul_of_pos_right hM hr
      _ = ρ := div_mul_cancel₀ ρ hr.ne'
  have hE0 : E 0 = 0 := rfl
  have hk₀_ne : Nat.find hex ≠ 0 := by
    intro hzero
    have hspec : θ ^ (E 0) * r < ρ := hzero ▸ Nat.find_spec hex
    rw [hE0, pow_zero, one_mul] at hspec
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
  have hk_hi : ρ ≤ θ ^ (E k) * r := not_lt.1 (Nat.find_min hex (hk ▸ Nat.lt_succ_self k))
  have hk_lo : θ ^ (E (k + 1)) * r < ρ := by
    have hs := Nat.find_spec hex
    rwa [hk] at hs
  have hθN_lt : θ ^ (E k) ≤ θ ^ (-(N : ℝ)) * (ρ / r) := by
    rw [Real.rpow_neg hθ0.le, Real.rpow_natCast, le_inv_mul_iff₀ (pow_pos hθ0 N)]
    have hE_bound : E (k + 1) ≤ E k + N :=
      Nat.add_le_add_left (hℓN (θ ^ (E k) * r) (hmem (E k))) (E k)
    calc θ ^ N * θ ^ (E k) = θ ^ (E k + N) := by rw [← pow_add, add_comm]
      _ ≤ θ ^ (E (k + 1)) := pow_right_anti₀ hθ0.le hθ1.le hE_bound
      _ ≤ ρ / r := ((lt_div_iff₀ hr).2 hk_lo).le
  have hpow_cmp : θ ^ ((Nat.cast (E k) : ℝ) * σ) ≤ θ ^ (-(N : ℝ) * σ) * (ρ / r) ^ σ := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hθ0.le (E k)) hθN_lt hσ
    rw [← Real.rpow_natCast θ (E k), ← Real.rpow_mul hθ0.le,
      Real.mul_rpow (Real.rpow_nonneg hθ0.le _) (div_pos hρ0 hr).le,
      ← Real.rpow_mul hθ0.le] at h1
    exact h1
  calc φ ρ ≤ φ (θ ^ (E k) * r) := hmono ⟨hρ0, hρr⟩ (hmem (E k)) hk_hi
    _ ≤ θ ^ ((Nat.cast (E k) : ℝ) * σ) * φ r := hE_dec k
    _ ≤ θ ^ (-(N : ℝ) * σ) * (ρ / r) ^ σ * φ r := mul_le_mul_of_nonneg_right hpow_cmp hφr

/-- **Decay at finitely many scales on `(0, R₀]` implies power decay.** Interval form of
`power_decay_of_finite_scale_decay` for `0 < ρ ≤ r ≤ R₀`. -/
theorem power_decay_of_finite_scale_decay_on {φ : ℝ → ℝ} {θ σ R₀ : ℝ} {N : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 ≤ σ)
    (hmono : MonotoneOn φ (Ioc 0 R₀)) (hφ0 : ∀ r ∈ Ioc 0 R₀, 0 ≤ φ r)
    (hstep : ∀ s ∈ Ioc 0 R₀, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ N ∧
      φ (θ ^ ℓ * s) ≤ θ ^ ((ℓ : ℝ) * σ) * φ s)
    {ρ r : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ r) (hrR₀ : r ≤ R₀) :
    φ ρ ≤ θ ^ (-(N : ℝ) * σ) * (ρ / r) ^ σ * φ r := by
  have hr0 : 0 < r := hρ0.trans_le hρr
  exact power_decay_of_finite_scale_decay hθ0 hθ1 hσ hr0
    (hmono.mono (Ioc_subset_Ioc_right hrR₀)) (hφ0 r ⟨hr0, hrR₀⟩)
    (fun s hs => hstep s (Ioc_subset_Ioc_right hrR₀ hs)) hρ0 hρr

/-- **Decay at finitely many scales on `(0, 1]` implies power decay (uniform constant `C`).**
Existential form matching `(θ, σ, N) ↦ C` for every nondecreasing nonnegative `φ` on `(0, 1]`. -/
theorem exists_power_decay_of_finite_scale_decay {θ σ : ℝ} {N : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ → ℝ}, MonotoneOn φ (Ioc 0 1) → (∀ r ∈ Ioc 0 1, 0 ≤ φ r) →
      (∀ s ∈ Ioc 0 1, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ N ∧
        φ (θ ^ ℓ * s) ≤ θ ^ ((ℓ : ℝ) * σ) * φ s) →
      ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ 1 → φ ρ ≤ C * (ρ / r) ^ σ * φ r :=
  ⟨θ ^ (-(N : ℝ) * σ), Real.rpow_pos_of_pos hθ0 _, fun hmono hφ0 hstep _ _ hρ0 hρr hr1 =>
    power_decay_of_finite_scale_decay_on hθ0 hθ1 hσ hmono hφ0 hstep hρ0 hρr hr1⟩

/-- **Single-scale decay implies power decay.** Specialization `N = 1` of
`power_decay_of_finite_scale_decay`. -/
theorem power_decay_of_single_scale_decay {φ : ℝ → ℝ} {θ σ r : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 ≤ σ) (hr : 0 < r)
    (hmono : MonotoneOn φ (Ioc 0 r)) (hφr : 0 ≤ φ r)
    (hstep : ∀ s ∈ Ioc 0 r, φ (θ * s) ≤ θ ^ σ * φ s)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ r) :
    φ ρ ≤ θ ^ (-σ) * (ρ / r) ^ σ * φ r := by
  have h1 := power_decay_of_finite_scale_decay (N := 1) hθ0 hθ1 hσ hr hmono hφr
    (fun s hs => ⟨1, le_rfl, le_rfl, by
      simpa only [pow_one, Nat.cast_one, one_mul] using hstep s hs⟩)
    hρ0 hρr
  simpa only [Nat.cast_one, neg_mul, one_mul] using h1

end FiniteScaleDecay

end AnalysisBase.Holder
