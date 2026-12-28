/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusFourierHs
import AnalysisBase.Sobolev.TorusHsEmbedding
import PDEBase.EuclideanLaplacian

/-!
# Polyharmonic resolvent `σ(I + Δ^{2k})` on the torus `𝕋ᵈ`

For `σ > 0` and integer `k ≥ 1`, the periodic polyharmonic operator `σ(I + Δ^{2k})` acts on
Fourier coefficients by the strictly positive elliptic multiplier
`ξ ↦ σ * (1 + (4π² |ξ|²)^{2k})`. It defines a continuous linear isomorphism
`TorusHs d (s + 4k) ≃L[ℝ] TorusHs d s` for every `s ≥ 0`, with compact resolvent
`(σ(I + Δ^{2k}))⁻¹` on `H^s(𝕋ᵈ)` and on `L²(𝕋ᵈ)`, `H^{2k}` coercivity on `L²`, and agreement
with Mathlib's iterated classical Laplacian `Δ^[2k]` on `SmoothPeriodic d`.

## Main results

* `PDEBase.Elliptic.polyharmonicSymbol`: the Fourier symbol `σ(1 + (4π²|ξ|²)^{2k})` and its
  two-sided equivalence with `(1 + |ξ|²)^{2k}`.
* `PDEBase.Elliptic.polyharmonicOpEquiv`: the continuous linear isomorphism
  `TorusHs d (s + 4k) ≃L[ℝ] TorusHs d s` for `σ > 0`, `k ≥ 1`, and `s ≥ 0`.
* `PDEBase.Elliptic.isCompactOperator_polyharmonicResolventOnHs` and
  `PDEBase.Elliptic.isCompactOperator_polyharmonicResolventOnL2`: compactness of the resolvent
  on `H^s(𝕋ᵈ)` and on `L²(𝕋ᵈ)`.
* `PDEBase.Elliptic.polyharmonicOp_coercive`: `L²`-inner-product coercivity against `‖u‖_{H^{2k}}²`.
* `PDEBase.Elliptic.polyharmonicOp_smoothPeriodic` and
  `PDEBase.Elliptic.polyharmonicOp_smoothPeriodic_ae`: identification with `σ(I + Δ^[2k])` on
  `SmoothPeriodic d` via `PDEBase.laplacian_eq_sum_fderiv_euclidean`.
-/

open MeasureTheory Set Filter Topology Function Laplacian
open scoped ENNReal ComplexConjugate ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev

namespace PDEBase.Elliptic

noncomputable section

/-! ### Polyharmonic Fourier symbol and two-sided weight bounds -/

/-- Fourier multiplier symbol `σ(1 + (4π² |ξ|²)^{2k})` of `σ(I + Δ^{2k})` on `𝕋ᵈ`. -/
def polyharmonicSymbol {d : ℕ} (σ : ℝ) (k : ℕ) (ξ : Fin d → ℤ) : ℝ :=
  σ * (1 + (4 * Real.pi ^ 2 * ∑ i : Fin d, (ξ i : ℝ) ^ 2) ^ (2 * k))

/-- For `σ > 0`, `polyharmonicSymbol σ k ξ` is strictly positive for all `ξ ∈ ℤᵈ`. -/
theorem polyharmonicSymbol_pos {d : ℕ} {σ : ℝ} {k : ℕ} (hσ : 0 < σ) (ξ : Fin d → ℤ) :
    0 < polyharmonicSymbol σ k ξ := by
  have hsum : 0 ≤ ∑ i : Fin d, (ξ i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i : ℝ)
  have hpi : 0 ≤ 4 * Real.pi ^ 2 * ∑ i : Fin d, (ξ i : ℝ) ^ 2 := by positivity
  exact mul_pos hσ (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (pow_nonneg hpi (2 * k))))

/-- The polyharmonic symbol is even in the frequency `ξ`. -/
@[simp]
theorem polyharmonicSymbol_neg_freq {d : ℕ} (σ : ℝ) (k : ℕ) (ξ : Fin d → ℤ) :
    polyharmonicSymbol σ k (-ξ) = polyharmonicSymbol σ k ξ := by
  simp [polyharmonicSymbol]

private theorem one_le_four_pi_sq : 1 ≤ 4 * Real.pi ^ 2 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

private theorem one_add_pow_le_two_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (1 + r) ^ n ≤ 2 ^ n * (1 + r ^ n) := by
  by_cases hr1 : r ≤ 1
  · have h1 : (1 + r) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h2 : (1 : ℝ) ≤ 1 + r ^ n := le_add_of_nonneg_right (pow_nonneg hr n)
    calc (1 + r) ^ n ≤ 2 ^ n * 1 := by simpa using h1
      _ ≤ 2 ^ n * (1 + r ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)
  · have h1r : 1 + r ≤ 2 * r := by linarith
    have hpow : (1 + r) ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ (by linarith) h1r n
    have h2 : r ^ n ≤ 1 + r ^ n := le_add_of_nonneg_left zero_le_one
    calc (1 + r) ^ n ≤ (2 * r) ^ n := hpow
      _ = 2 ^ n * r ^ n := by rw [mul_pow]
      _ ≤ 2 ^ n * (1 + r ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem one_add_pow_le_pow_one_add {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    1 + r ^ n ≤ (1 + r) ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have ihm := ih hm
      have hmul : 1 + r ^ (m + 1) ≤ (1 + r) * (1 + r ^ m) := by
        have hm0 : 0 ≤ r ^ m := pow_nonneg hr m
        nlinarith [pow_succ r m]
      have h1r0 : (0 : ℝ) ≤ 1 + r := by linarith
      exact (hmul.trans (mul_le_mul_of_nonneg_left ihm h1r0)).trans_eq (pow_succ' (1 + r) m).symm

/-- Lower bound comparing `polyharmonicSymbol` with `fourierWeight (2 * k)`. -/
theorem polyharmonicSymbol_lower_bound {d : ℕ} {σ : ℝ} {k : ℕ} (hσ : 0 < σ) (ξ : Fin d → ℤ) :
    σ * ((2 : ℝ) ^ (2 * k))⁻¹ * fourierWeight (2 * (k : ℝ)) ξ ≤
      polyharmonicSymbol σ k ξ := by
  let r : ℝ := ∑ i : Fin d, (ξ i : ℝ) ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i : ℝ)
  have hw : fourierWeight (2 * (k : ℝ)) ξ = (1 + r) ^ (2 * k) := by
    rw [fourierWeight, ← Real.rpow_natCast (1 + r) (2 * k)]
    congr 1
    push_cast
    ring
  have h4pi : r ≤ 4 * Real.pi ^ 2 * r := le_mul_of_one_le_left hr one_le_four_pi_sq
  have hpow_r : r ^ (2 * k) ≤ (4 * Real.pi ^ 2 * r) ^ (2 * k) :=
    pow_le_pow_left₀ hr h4pi (2 * k)
  have hmain : (1 + r) ^ (2 * k) ≤
      2 ^ (2 * k) * (1 + (4 * Real.pi ^ 2 * r) ^ (2 * k)) := by
    calc (1 + r) ^ (2 * k) ≤ 2 ^ (2 * k) * (1 + r ^ (2 * k)) := one_add_pow_le_two_pow hr (2 * k)
      _ ≤ 2 ^ (2 * k) * (1 + (4 * Real.pi ^ 2 * r) ^ (2 * k)) := by gcongr
  rw [hw, polyharmonicSymbol]
  have hdiv : ((2 : ℝ) ^ (2 * k))⁻¹ * (1 + r) ^ (2 * k) ≤
      1 + (4 * Real.pi ^ 2 * r) ^ (2 * k) := by
    have h2pos : (0 : ℝ) < 2 ^ (2 * k) := by positivity
    rw [← inv_mul_cancel_left₀ h2pos.ne' (1 + (4 * Real.pi ^ 2 * r) ^ (2 * k))]
    exact mul_le_mul_of_nonneg_left hmain (inv_pos.mpr h2pos).le
  calc σ * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 + r) ^ (2 * k)
      = σ * (((2 : ℝ) ^ (2 * k))⁻¹ * (1 + r) ^ (2 * k)) := by ring
    _ ≤ σ * (1 + (4 * Real.pi ^ 2 * r) ^ (2 * k)) := mul_le_mul_of_nonneg_left hdiv hσ.le

/-- Upper bound comparing `polyharmonicSymbol` with `fourierWeight (2 * k)` when `k ≥ 1`. -/
theorem polyharmonicSymbol_upper_bound {d : ℕ} {σ : ℝ} {k : ℕ} (hσ : 0 < σ) (hk : 1 ≤ k)
    (ξ : Fin d → ℤ) :
    polyharmonicSymbol σ k ξ ≤
      σ * (4 * Real.pi ^ 2) ^ (2 * k) * fourierWeight (2 * (k : ℝ)) ξ := by
  let r : ℝ := ∑ i : Fin d, (ξ i : ℝ) ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i : ℝ)
  have hw : fourierWeight (2 * (k : ℝ)) ξ = (1 + r) ^ (2 * k) := by
    rw [fourierWeight, ← Real.rpow_natCast (1 + r) (2 * k)]
    congr 1
    push_cast
    ring
  have h1pi : (1 : ℝ) ≤ (4 * Real.pi ^ 2) ^ (2 * k) := one_le_pow₀ one_le_four_pi_sq
  have hk2 : 1 ≤ 2 * k := by omega
  have hpow : 1 + (4 * Real.pi ^ 2 * r) ^ (2 * k) ≤
      (4 * Real.pi ^ 2) ^ (2 * k) * (1 + r) ^ (2 * k) := by
    calc 1 + (4 * Real.pi ^ 2 * r) ^ (2 * k)
        ≤ (4 * Real.pi ^ 2) ^ (2 * k) + (4 * Real.pi ^ 2) ^ (2 * k) * r ^ (2 * k) := by
          rw [mul_pow]; exact add_le_add_left h1pi _
      _ = (4 * Real.pi ^ 2) ^ (2 * k) * (1 + r ^ (2 * k)) := by ring
      _ ≤ (4 * Real.pi ^ 2) ^ (2 * k) * (1 + r) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le_pow_one_add hr hk2) (by positivity)
  rw [hw, polyharmonicSymbol]
  calc σ * (1 + (4 * Real.pi ^ 2 * r) ^ (2 * k))
      ≤ σ * ((4 * Real.pi ^ 2) ^ (2 * k) * (1 + r) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hpow hσ.le
    _ = σ * (4 * Real.pi ^ 2) ^ (2 * k) * (1 + r) ^ (2 * k) := by ring

/-! ### Continuous Fourier multipliers and `H^{s + 4k} ≃L[ℝ] H^s` -/

private theorem weight_half_add_two_k {d : ℕ} (s : ℝ) (k : ℕ) (ξ : Fin d → ℤ) :
    fourierWeight ((s + 4 * (k : ℝ)) / 2) ξ =
      fourierWeight (2 * (k : ℝ)) ξ * fourierWeight (s / 2) ξ := by
  rw [← fourierWeight_add]
  congr 1
  ring

private def fourierMultiplierFun {d : ℕ} (s₁ s₂ : ℝ) (hs₂ : 0 ≤ s₂)
    (m : (Fin d → ℤ) → ℝ) (C : ℝ) (hm_even : ∀ ξ, m (-ξ) = m ξ)
    (hm_bound : ∀ ξ, |m ξ| * fourierWeight (s₂ / 2) ξ ≤ C * fourierWeight (s₁ / 2) ξ)
    (u : TorusHs d s₁) : TorusHs d s₂ :=
  let cFun : (Fin d → ℤ) → ℂ := fun ξ =>
    ((fourierWeight (s₂ / 2) ξ : ℝ) : ℂ) * (((m ξ : ℝ) : ℂ) * torusFourierCoeff u.toL2 ξ)
  have hc_mem : Memℓp cFun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum_u : Summable (fun ξ => C ^ 2 *
        (fourierWeight s₁ ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2)) :=
      u.mem.mul_left (C ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ξ => ?_) hsum_u
    have hnorm : ‖cFun ξ‖ = (|m ξ| * fourierWeight (s₂ / 2) ξ) * ‖torusFourierCoeff u.toL2 ξ‖ := by
      dsimp [cFun]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (fourierWeight_pos _ ξ).le, Real.norm_eq_abs]
      ring
    have hnorm_le : ‖cFun ξ‖ ≤ C * fourierWeight (s₁ / 2) ξ * ‖torusFourierCoeff u.toL2 ξ‖ := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (hm_bound ξ) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg (cFun ξ)) hnorm_le 2
    rw [mul_pow, mul_pow, fourierWeight_half_sq] at hsq
    calc ‖cFun ξ‖ ^ 2 ≤ C ^ 2 * fourierWeight s₁ ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2 := hsq
      _ = C ^ 2 * (fourierWeight s₁ ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2) := by ring
  have hc_herm : ∀ ξ, cFun (-ξ) = conj (cFun ξ) := fun ξ => by
    dsimp [cFun]
    rw [fourierWeight_neg_freq, hm_even ξ, torusFourierCoeff_conj_symm, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
  torusHsOfHermitian hs₂ ⟨cFun, hc_mem⟩ hc_herm

private theorem torusFourierCoeff_fourierMultiplierFun {d : ℕ} {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (m : (Fin d → ℤ) → ℝ) (C : ℝ) (hm_even : ∀ ξ, m (-ξ) = m ξ)
    (hm_bound : ∀ ξ, |m ξ| * fourierWeight (s₂ / 2) ξ ≤ C * fourierWeight (s₁ / 2) ξ)
    (u : TorusHs d s₁) (ξ : Fin d → ℤ) :
    torusFourierCoeff (fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound u).toL2 ξ =
      ((m ξ : ℝ) : ℂ) * torusFourierCoeff u.toL2 ξ := by
  dsimp [fourierMultiplierFun]
  rw [torusFourierCoeff_torusHsOfHermitian hs₂ _ _ ξ, ← mul_assoc, ← Complex.ofReal_mul,
    ← fourierWeight_add, show -s₂ / 2 + s₂ / 2 = 0 by ring, fourierWeight, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

private def fourierMultiplier {d : ℕ} (s₁ s₂ : ℝ) (hs₂ : 0 ≤ s₂)
    (m : (Fin d → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm_even : ∀ ξ, m (-ξ) = m ξ)
    (hm_bound : ∀ ξ, |m ξ| * fourierWeight (s₂ / 2) ξ ≤ C * fourierWeight (s₁ / 2) ξ) :
    TorusHs d s₁ →L[ℝ] TorusHs d s₂ :=
  LinearMap.mkContinuous
    { toFun := fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound
      map_add' := fun u v => by
        ext1
        refine torusFourierCoeff_injective (funext fun ξ => ?_)
        have huv : (u + v).toL2 = u.toL2 + v.toL2 := rfl
        have hadd : (fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound u +
            fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound v).toL2 =
            (fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound u).toL2 +
              (fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound v).toL2 := rfl
        rw [hadd, torusFourierCoeff_add, torusFourierCoeff_fourierMultiplierFun,
          torusFourierCoeff_fourierMultiplierFun, torusFourierCoeff_fourierMultiplierFun, huv,
          torusFourierCoeff_add, mul_add]
      map_smul' := fun r u => by
        ext1
        refine torusFourierCoeff_injective (funext fun ξ => ?_)
        have hru : (r • u).toL2 = r • u.toL2 := rfl
        have hsm : (r • fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound u).toL2 =
            r • (fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound u).toL2 := rfl
        rw [RingHom.id_apply, hsm, torusFourierCoeff_smul, torusFourierCoeff_fourierMultiplierFun,
          torusFourierCoeff_fourierMultiplierFun, hru, torusFourierCoeff_smul]
        ring }
    C fun u => by
      refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg u))
      rw [mul_pow, torusHs_norm_sq_eq_tsum, torusHs_norm_sq_eq_tsum]
      have hterm : ∀ ξ : Fin d → ℤ,
          fourierWeight s₂ ξ * ‖torusFourierCoeff
            (fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound u).toL2 ξ‖ ^ 2 ≤
            C ^ 2 * (fourierWeight s₁ ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2) := fun ξ => by
        rw [torusFourierCoeff_fourierMultiplierFun]
        have h1 : fourierWeight s₂ ξ * ‖((m ξ : ℝ) : ℂ) * torusFourierCoeff u.toL2 ξ‖ ^ 2 =
            (|m ξ| * fourierWeight (s₂ / 2) ξ) ^ 2 * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
            fourierWeight_half_sq]
          ring
        have h2 : (|m ξ| * fourierWeight (s₂ / 2) ξ) ^ 2 ≤ C ^ 2 * fourierWeight s₁ ξ := by
          have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (fourierWeight_pos _ ξ).le)
            (hm_bound ξ) 2
          calc (|m ξ| * fourierWeight (s₂ / 2) ξ) ^ 2
              ≤ (C * fourierWeight (s₁ / 2) ξ) ^ 2 := hsq
            _ = C ^ 2 * fourierWeight s₁ ξ := by rw [mul_pow, fourierWeight_half_sq]
        rw [h1]
        calc (|m ξ| * fourierWeight (s₂ / 2) ξ) ^ 2 * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2
            ≤ (C ^ 2 * fourierWeight s₁ ξ) * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ = C ^ 2 * (fourierWeight s₁ ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2) := by ring
      rw [← tsum_mul_left]
      exact (fourierMultiplierFun s₁ s₂ hs₂ m C hm_even hm_bound u).mem.tsum_le_tsum hterm
        (u.mem.mul_left _)

private theorem torusFourierCoeff_fourierMultiplier {d : ℕ} {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (m : (Fin d → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm_even : ∀ ξ, m (-ξ) = m ξ)
    (hm_bound : ∀ ξ, |m ξ| * fourierWeight (s₂ / 2) ξ ≤ C * fourierWeight (s₁ / 2) ξ)
    (u : TorusHs d s₁) (ξ : Fin d → ℤ) :
    torusFourierCoeff (fourierMultiplier s₁ s₂ hs₂ m C hC hm_even hm_bound u).toL2 ξ =
      ((m ξ : ℝ) : ℂ) * torusFourierCoeff u.toL2 ξ :=
  torusFourierCoeff_fourierMultiplierFun hs₂ m C hm_even hm_bound u ξ

/-- The polyharmonic differential operator `σ(I + Δ^{2k}) : H^{s + 4k}(𝕋ᵈ) →L[ℝ] H^s(𝕋ᵈ)`
for `σ > 0`, integer `k ≥ 1`, and `s ≥ 0`. -/
def polyharmonicOp (d : ℕ) (σ : ℝ) (k : ℕ) (s : ℝ) (hσ : 0 < σ) (hk : 1 ≤ k) (hs : 0 ≤ s) :
    TorusHs d (s + 4 * (k : ℝ)) →L[ℝ] TorusHs d s :=
  fourierMultiplier (s + 4 * (k : ℝ)) s hs (polyharmonicSymbol σ k)
    (σ * (4 * Real.pi ^ 2) ^ (2 * k)) (by positivity)
    (polyharmonicSymbol_neg_freq σ k) fun ξ => by
      rw [abs_of_pos (polyharmonicSymbol_pos hσ ξ)]
      calc polyharmonicSymbol σ k ξ * fourierWeight (s / 2) ξ
          ≤ (σ * (4 * Real.pi ^ 2) ^ (2 * k) * fourierWeight (2 * (k : ℝ)) ξ) *
              fourierWeight (s / 2) ξ :=
            mul_le_mul_of_nonneg_right (polyharmonicSymbol_upper_bound hσ hk ξ)
              (fourierWeight_pos _ ξ).le
        _ = (σ * (4 * Real.pi ^ 2) ^ (2 * k)) * fourierWeight ((s + 4 * (k : ℝ)) / 2) ξ := by
            rw [mul_assoc, ← weight_half_add_two_k]

/-- Fourier coefficient formula for `polyharmonicOp`:
`((σ(I + Δ^{2k}) u)̂(ξ)) = polyharmonicSymbol σ k ξ * û(ξ)`. -/
@[simp]
theorem torusFourierCoeff_polyharmonicOp {d : ℕ} {σ s : ℝ} {k : ℕ}
    (hσ : 0 < σ) (hk : 1 ≤ k) (hs : 0 ≤ s) (u : TorusHs d (s + 4 * (k : ℝ)))
    (ξ : Fin d → ℤ) :
    torusFourierCoeff (polyharmonicOp d σ k s hσ hk hs u).toL2 ξ =
      ((polyharmonicSymbol σ k ξ : ℝ) : ℂ) * torusFourierCoeff u.toL2 ξ :=
  torusFourierCoeff_fourierMultiplier hs _ _ _ _ _ u ξ

/-- The polyharmonic resolvent `(σ(I + Δ^{2k}))⁻¹ : H^s(𝕋ᵈ) →L[ℝ] H^{s + 4k}(𝕋ᵈ)` for
`σ > 0`, integer `k ≥ 1`, and `s ≥ 0`. -/
def polyharmonicResolvent (d : ℕ) (σ : ℝ) (k : ℕ) (s : ℝ) (hσ : 0 < σ) (hs : 0 ≤ s) :
    TorusHs d s →L[ℝ] TorusHs d (s + 4 * (k : ℝ)) :=
  fourierMultiplier s (s + 4 * (k : ℝ)) (by positivity)
    (fun ξ => (polyharmonicSymbol σ k ξ)⁻¹)
    (((2 : ℝ) ^ (2 * k)) / σ) (by positivity)
    (fun ξ => by simp [polyharmonicSymbol_neg_freq]) fun ξ => by
      have hsym_pos := polyharmonicSymbol_pos (d := d) (k := k) hσ ξ
      rw [abs_of_pos (inv_pos.mpr hsym_pos), weight_half_add_two_k]
      have hlow := polyharmonicSymbol_lower_bound (d := d) hσ (k := k) ξ
      have hfrac : fourierWeight (2 * (k : ℝ)) ξ * (polyharmonicSymbol σ k ξ)⁻¹ ≤
          (2 : ℝ) ^ (2 * k) / σ := by
        have hpos_coef : 0 < σ * ((2 : ℝ) ^ (2 * k))⁻¹ := by positivity
        calc fourierWeight (2 * (k : ℝ)) ξ * (polyharmonicSymbol σ k ξ)⁻¹
            ≤ ((σ * ((2 : ℝ) ^ (2 * k))⁻¹)⁻¹ * polyharmonicSymbol σ k ξ) *
                (polyharmonicSymbol σ k ξ)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hsym_pos).le
              rw [le_inv_mul_iff₀ hpos_coef]
              exact hlow
          _ = (σ * ((2 : ℝ) ^ (2 * k))⁻¹)⁻¹ *
                (polyharmonicSymbol σ k ξ * (polyharmonicSymbol σ k ξ)⁻¹) := by ring
          _ = (2 : ℝ) ^ (2 * k) / σ := by
              rw [mul_inv_cancel₀ hsym_pos.ne', mul_one, mul_inv, inv_inv, div_eq_mul_inv]
              ring
      calc (polyharmonicSymbol σ k ξ)⁻¹ *
            (fourierWeight (2 * (k : ℝ)) ξ * fourierWeight (s / 2) ξ)
          = (fourierWeight (2 * (k : ℝ)) ξ * (polyharmonicSymbol σ k ξ)⁻¹) *
              fourierWeight (s / 2) ξ := by ring
        _ ≤ ((2 : ℝ) ^ (2 * k) / σ) * fourierWeight (s / 2) ξ :=
            mul_le_mul_of_nonneg_right hfrac (fourierWeight_pos _ ξ).le

/-- Fourier coefficient formula for `polyharmonicResolvent`. -/
@[simp]
theorem torusFourierCoeff_polyharmonicResolvent {d : ℕ} {σ s : ℝ} {k : ℕ}
    (hσ : 0 < σ) (hs : 0 ≤ s) (f : TorusHs d s) (ξ : Fin d → ℤ) :
    torusFourierCoeff (polyharmonicResolvent d σ k s hσ hs f).toL2 ξ =
      (((polyharmonicSymbol σ k ξ)⁻¹ : ℝ) : ℂ) * torusFourierCoeff f.toL2 ξ :=
  torusFourierCoeff_fourierMultiplier (by positivity) _ _ _ _ _ f ξ

/-- Continuous linear isomorphism `σ(I + Δ^{2k}) : H^{s + 4k}(𝕋ᵈ) ≃L[ℝ] H^s(𝕋ᵈ)` for
`σ > 0`, integer `k ≥ 1`, and `s ≥ 0`. -/
def polyharmonicOpEquiv (d : ℕ) (σ : ℝ) (k : ℕ) (s : ℝ) (hσ : 0 < σ) (hk : 1 ≤ k)
    (hs : 0 ≤ s) :
    TorusHs d (s + 4 * (k : ℝ)) ≃L[ℝ] TorusHs d s :=
  ContinuousLinearEquiv.equivOfInverse
    (polyharmonicOp d σ k s hσ hk hs)
    (polyharmonicResolvent d σ k s hσ hs)
    (fun u => by
      ext1
      refine torusFourierCoeff_injective (funext fun ξ => ?_)
      rw [torusFourierCoeff_polyharmonicResolvent, torusFourierCoeff_polyharmonicOp, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (polyharmonicSymbol_pos hσ ξ).ne',
        Complex.ofReal_one, one_mul])
    (fun f => by
      ext1
      refine torusFourierCoeff_injective (funext fun ξ => ?_)
      rw [torusFourierCoeff_polyharmonicOp, torusFourierCoeff_polyharmonicResolvent, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (polyharmonicSymbol_pos hσ ξ).ne',
        Complex.ofReal_one, one_mul])

/-- Applying `polyharmonicOpEquiv` equals applying `polyharmonicOp`. -/
@[simp]
theorem polyharmonicOpEquiv_apply {d : ℕ} {σ s : ℝ} {k : ℕ} (hσ : 0 < σ) (hk : 1 ≤ k)
    (hs : 0 ≤ s) (u : TorusHs d (s + 4 * (k : ℝ))) :
    polyharmonicOpEquiv d σ k s hσ hk hs u = polyharmonicOp d σ k s hσ hk hs u := rfl

/-- The inverse of `polyharmonicOpEquiv` equals `polyharmonicResolvent`. -/
@[simp]
theorem polyharmonicOpEquiv_symm_apply {d : ℕ} {σ s : ℝ} {k : ℕ} (hσ : 0 < σ) (hk : 1 ≤ k)
    (hs : 0 ≤ s) (f : TorusHs d s) :
    (polyharmonicOpEquiv d σ k s hσ hk hs).symm f =
      polyharmonicResolvent d σ k s hσ hs f := rfl

/-! ### Compactness of the resolvent on `H^s(𝕋ᵈ)` and on `L²(𝕋ᵈ)` -/

/-- The polyharmonic resolvent viewed as a bounded self-map `H^s(𝕋ᵈ) →L[ℝ] H^s(𝕋ᵈ)`. -/
def polyharmonicResolventOnHs (d : ℕ) (σ : ℝ) (k : ℕ) (s : ℝ) (hσ : 0 < σ) (hs : 0 ≤ s) :
    TorusHs d s →L[ℝ] TorusHs d s :=
  (torusHsInclusion (d := d) (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * (k : ℝ)))).comp
    (polyharmonicResolvent d σ k s hσ hs)

/-- For `σ > 0`, `k ≥ 1`, and `s ≥ 0`, `polyharmonicResolventOnHs d σ k s hσ hs` is a compact
operator on `TorusHs d s`. -/
theorem isCompactOperator_polyharmonicResolventOnHs {d : ℕ} {σ s : ℝ} {k : ℕ}
    (hσ : 0 < σ) (hk : 1 ≤ k) (hs : 0 ≤ s) :
    IsCompactOperator (polyharmonicResolventOnHs d σ k s hσ hs) := by
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hlt : s < s + 4 * (k : ℝ) := by linarith
  exact (isCompactOperator_torusHsInclusion hs hlt).comp_clm _

/-- The polyharmonic resolvent viewed as a bounded operator `L²(𝕋ᵈ) →L[ℝ] L²(𝕋ᵈ)`. -/
def polyharmonicResolventOnL2 (d : ℕ) (σ : ℝ) (k : ℕ) (hσ : 0 < σ) :
    Lp ℝ 2 (torusMeasure d) →L[ℝ] Lp ℝ 2 (torusMeasure d) :=
  (torusHsZeroEquivL2 d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((polyharmonicResolventOnHs d σ k 0 hσ le_rfl).comp
      (torusHsZeroEquivL2 d).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- For `σ > 0` and integer `k ≥ 1`, `polyharmonicResolventOnL2 d σ k hσ` is a compact
operator on `L²(𝕋ᵈ)`. -/
theorem isCompactOperator_polyharmonicResolventOnL2 {d : ℕ} {σ : ℝ} {k : ℕ}
    (hσ : 0 < σ) (hk : 1 ≤ k) :
    IsCompactOperator (polyharmonicResolventOnL2 d σ k hσ) := by
  let eFwd : TorusHs d 0 →L[ℝ] Lp ℝ 2 (torusMeasure d) :=
    (torusHsZeroEquivL2 d).toContinuousLinearEquiv.toContinuousLinearMap
  let eBwd : Lp ℝ 2 (torusMeasure d) →L[ℝ] TorusHs d 0 :=
    (torusHsZeroEquivL2 d).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : IsCompactOperator
      (fun x => eFwd (polyharmonicResolventOnHs d σ k 0 hσ le_rfl (eBwd x))) :=
    ((isCompactOperator_polyharmonicResolventOnHs hσ hk le_rfl).comp_clm eBwd).clm_comp eFwd
  simpa only [polyharmonicResolventOnL2, ContinuousLinearMap.coe_comp, Function.comp_def] using
    hcomp

/-! ### Coercivity of `σ(I + Δ^{2k})` in `L²` against `H^{2k}` -/

/-- `L²`-inner-product coercivity of `σ(I + Δ^{2k})` against `‖u‖_{H^{2k}}²`:
`((2 : ℝ)^(2*k))⁻¹ * σ * ‖u‖_{H^{2k}}² ≤ ⟨σ(I + Δ^{2k})u, u⟩_{L²}`. -/
theorem polyharmonicOp_coercive {d : ℕ} {σ : ℝ} {k : ℕ} (hσ : 0 < σ) (hk : 1 ≤ k)
    (u : TorusHs d (0 + 4 * (k : ℝ))) :
    ((2 : ℝ) ^ (2 * k))⁻¹ * σ *
        ‖torusHsInclusion (d := d) (show 2 * (k : ℝ) ≤ 0 + 4 * (k : ℝ) by linarith) u‖ ^ 2 ≤
      inner ℝ (polyharmonicOp d σ k 0 hσ hk le_rfl u).toL2 u.toL2 := by
  have hinner := hasSum_inner_torusFourierCoeff
    (polyharmonicOp d σ k 0 hσ hk le_rfl u).toL2 u.toL2
  have hterm_eq : ∀ ξ : Fin d → ℤ,
      polyharmonicSymbol σ k ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2 =
        (conj (torusFourierCoeff (polyharmonicOp d σ k 0 hσ hk le_rfl u).toL2 ξ) *
          torusFourierCoeff u.toL2 ξ).re := fun ξ => by
    rw [torusFourierCoeff_polyharmonicOp, map_mul, Complex.conj_ofReal, mul_assoc,
      mul_comm (conj _), Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  have hhas_sym : HasSum
      (fun ξ : Fin d → ℤ => polyharmonicSymbol σ k ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2)
      (inner ℝ (polyharmonicOp d σ k 0 hσ hk le_rfl u).toL2 u.toL2) :=
    hinner.congr_fun hterm_eq
  let v : TorusHs d (2 * (k : ℝ)) :=
    torusHsInclusion (d := d) (show 2 * (k : ℝ) ≤ 0 + 4 * (k : ℝ) by linarith) u
  have hnorm_v : ‖v‖ ^ 2 =
      ∑' ξ : Fin d → ℤ, fourierWeight (2 * (k : ℝ)) ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2 := by
    rw [torusHs_norm_sq_eq_tsum]
    rfl
  have hhas_v : HasSum
      (fun ξ : Fin d → ℤ =>
        ((2 : ℝ) ^ (2 * k))⁻¹ * σ *
          (fourierWeight (2 * (k : ℝ)) ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2))
      (((2 : ℝ) ^ (2 * k))⁻¹ * σ * ‖v‖ ^ 2) := by
    rw [hnorm_v]
    exact (v.mem.hasSum).mul_left (((2 : ℝ) ^ (2 * k))⁻¹ * σ)
  refine hasSum_le (fun ξ => ?_) hhas_v hhas_sym
  have hlow := polyharmonicSymbol_lower_bound (d := d) hσ (k := k) ξ
  calc ((2 : ℝ) ^ (2 * k))⁻¹ * σ *
        (fourierWeight (2 * (k : ℝ)) ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2)
      = (σ * ((2 : ℝ) ^ (2 * k))⁻¹ * fourierWeight (2 * (k : ℝ)) ξ) *
          ‖torusFourierCoeff u.toL2 ξ‖ ^ 2 := by ring
    _ ≤ polyharmonicSymbol σ k ξ * ‖torusFourierCoeff u.toL2 ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hlow (sq_nonneg _)

/-! ### Identification with Mathlib's iterated classical Laplacian on `SmoothPeriodic d` -/

/-- Coordinate partial derivative `partialDeriv i` on `SmoothPeriodic d`, preserving `C^∞`
smoothness and `ℤᵈ`-periodicity. -/
def smoothPeriodicPartial {d : ℕ} (i : Fin d) (φ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun := partialDeriv i φ.toFun
  smooth := by
    have hf : ContDiff ℝ ∞ (fderiv ℝ φ.toFun) := φ.smooth.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hf
  periodic k x := by
    simp only [partialDeriv]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) =>
        φ.toFun (y + WithLp.toLp 2 (fun j => (k j : ℝ)))) = φ.toFun :=
      funext (φ.periodic k)
    have hfd : fderiv ℝ φ.toFun (x + WithLp.toLp 2 (fun j => (k j : ℝ))) =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
          φ.toFun (y + WithLp.toLp 2 (fun j => (k j : ℝ)))) x := by
      have h := fderiv_comp_add_right (𝕜 := ℝ) (f := φ.toFun)
        (WithLp.toLp 2 (fun j => (k j : ℝ))) (x := x)
      exact h.symm
    rw [hfd, hfun]

/-- Classical Laplacian `Δ φ = ∑ i, ∂ᵢ ∂ᵢ φ` on `SmoothPeriodic d`. -/
def smoothPeriodicLaplacian {d : ℕ} (φ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := ∑ i : Fin d, partialDeriv i (partialDeriv i φ.toFun) x
  smooth := ContDiff.sum fun i _ => (smoothPeriodicPartial i (smoothPeriodicPartial i φ)).smooth
  periodic k x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (smoothPeriodicPartial i (smoothPeriodicPartial i φ)).periodic k x

/-- On `SmoothPeriodic d`, `smoothPeriodicLaplacian φ` agrees everywhere with Mathlib's
Euclidean Laplacian `Δ φ.toFun`. -/
theorem smoothPeriodicLaplacian_toFun {d : ℕ} (φ : SmoothPeriodic d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (smoothPeriodicLaplacian φ).toFun x = Δ φ.toFun x := by
  change (∑ i : Fin d, partialDeriv i (partialDeriv i φ.toFun) x) = Δ φ.toFun x
  rw [PDEBase.laplacian_eq_sum_fderiv_euclidean]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ.toFun) x :=
    ((φ.smooth.fderiv_right (m := 1) (by simp)).differentiable (by decide)) x
  have hcomp := (L.hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
  have hpart : partialDeriv i φ.toFun = L ∘ fderiv ℝ φ.toFun := rfl
  change fderiv ℝ (partialDeriv i φ.toFun) x (EuclideanSpace.single i 1) = _
  rw [hpart, hcomp]
  rfl

/-- Iterating `smoothPeriodicLaplacian` agrees everywhere with iterating `Δ`. -/
theorem smoothPeriodicLaplacian_iterate_toFun {d : ℕ} (n : ℕ) (φ : SmoothPeriodic d) :
    (smoothPeriodicLaplacian^[n] φ).toFun = Δ^[n] φ.toFun := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', smoothPeriodicLaplacian_toFun,
      ih]

/-- Fourier coefficient formula for `smoothPeriodicPartial`. -/
theorem torusFourierCoeff_smoothPeriodicPartial {d : ℕ} (i : Fin d) (φ : SmoothPeriodic d)
    (ξ : Fin d → ℤ) :
    torusFourierCoeff (Torus.value (Torus.ofSmooth 2 (smoothPeriodicPartial i φ))) ξ =
      2 * Real.pi * Complex.I * ξ i *
        torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ := by
  have heq : Torus.value (Torus.ofSmooth 2 (smoothPeriodicPartial i φ)) =
      Torus.gradient i (Torus.ofSmooth 2 φ) := by
    apply Lp.ext
    exact (Torus.value_ofSmooth 2 (smoothPeriodicPartial i φ)).trans
      (Torus.gradient_ofSmooth 2 φ i).symm
  rw [heq]
  exact torus_mFourierCoeff_gradient (Torus.ofSmooth 2 φ) i ξ

private theorem torusFourierCoeff_finset_sum {d : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Lp ℝ 2 (torusMeasure d)) (ξ : Fin d → ℤ) :
    torusFourierCoeff (∑ i ∈ S, f i) ξ = ∑ i ∈ S, torusFourierCoeff (f i) ξ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, torusFourierCoeff_add, ih]

private theorem ae_eq_finset_sum_lp {d : ℕ} {ι : Type*} (S : Finset ι)
    (u : ι → Lp ℝ 2 (torusMeasure d)) (f : ι → UnitAddTorus (Fin d) → ℝ)
    (h : ∀ i ∈ S, (u i : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] f i) :
    ((∑ i ∈ S, u i : Lp ℝ 2 (torusMeasure d)) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun t => ∑ i ∈ S, f i t := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact (Lp.coeFn_zero ℝ 2 (torusMeasure d)).trans (Eventually.of_forall fun _ => by simp)
  | @insert a S ha ih =>
    have ha' := h a (Finset.mem_insert_self a S)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (u a) (∑ i ∈ S, u i)
    filter_upwards [hadd, ha', ih'] with t ht1 ht2 ht3
    rw [ht1, Pi.add_apply, ht2, ht3, Finset.sum_insert ha]

/-- Fourier coefficient formula for `smoothPeriodicLaplacian`:
`(Δφ)̂(ξ) = -(4π² |ξ|²) φ̂(ξ)`. -/
theorem torusFourierCoeff_smoothPeriodicLaplacian {d : ℕ} (φ : SmoothPeriodic d)
    (ξ : Fin d → ℤ) :
    torusFourierCoeff (Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian φ))) ξ =
      ((-(4 * Real.pi ^ 2 * ∑ i : Fin d, (ξ i : ℝ) ^ 2) : ℝ) : ℂ) *
        torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ := by
  have hsum_lp : Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian φ)) =
      ∑ i : Fin d,
        Torus.value (Torus.ofSmooth 2 (smoothPeriodicPartial i (smoothPeriodicPartial i φ))) := by
    apply Lp.ext
    have hae_sum : (∑ i : Fin d,
        Torus.value (Torus.ofSmooth 2 (smoothPeriodicPartial i (smoothPeriodicPartial i φ)))) =ᵐ[
          torusMeasure d]
        fun t => ∑ i : Fin d,
          (smoothPeriodicPartial i (smoothPeriodicPartial i φ)).toTorus t :=
      ae_eq_finset_sum_lp Finset.univ _ _ fun i _ =>
        Torus.value_ofSmooth 2 (smoothPeriodicPartial i (smoothPeriodicPartial i φ))
    exact (Torus.value_ofSmooth 2 (smoothPeriodicLaplacian φ)).trans hae_sum.symm
  rw [hsum_lp, torusFourierCoeff_finset_sum]
  have hterm : ∀ i : Fin d,
      torusFourierCoeff
          (Torus.value (Torus.ofSmooth 2 (smoothPeriodicPartial i (smoothPeriodicPartial i φ)))) ξ =
        ((-(4 * Real.pi ^ 2 * (ξ i : ℝ) ^ 2) : ℝ) : ℂ) *
          torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ := fun i => by
    rw [torusFourierCoeff_smoothPeriodicPartial, torusFourierCoeff_smoothPeriodicPartial]
    push_cast
    rw [← mul_assoc]
    congr 1
    calc (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (2 * Real.pi * Complex.I * (ξ i : ℂ))
        = 4 * Real.pi ^ 2 * (ξ i : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 4 * Real.pi ^ 2 * (ξ i : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = -(4 * Real.pi ^ 2 * (ξ i : ℂ) ^ 2) := by ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  push_cast
  simp [Finset.mul_sum, Finset.sum_neg_distrib]

/-- Fourier coefficient formula for `smoothPeriodicLaplacian^[n]`. -/
theorem torusFourierCoeff_iterate_smoothPeriodicLaplacian {d : ℕ} (n : ℕ)
    (φ : SmoothPeriodic d) (ξ : Fin d → ℤ) :
    torusFourierCoeff (Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[n] φ))) ξ =
      (((-(4 * Real.pi ^ 2 * ∑ i : Fin d, (ξ i : ℝ) ^ 2)) ^ n : ℝ) : ℂ) *
        torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', torusFourierCoeff_smoothPeriodicLaplacian, ih, ← mul_assoc,
      ← Complex.ofReal_mul]
    congr 2
    ring

/-- Every `SmoothPeriodic d` function defines an element of `TorusHs d s` for every `s : ℝ`. -/
theorem memTorusHs_smoothPeriodic {d : ℕ} (s : ℝ) (φ : SmoothPeriodic d) :
    MemTorusHs s (Torus.value (Torus.ofSmooth 2 φ)) := by
  let n : ℕ := Nat.ceil (max s 0)
  have hs_le : s ≤ 2 * (n : ℝ) := by
    have h1 : s ≤ max s 0 := le_max_left s 0
    have h2 : max s 0 ≤ (n : ℝ) := Nat.le_ceil (max s 0)
    have h3 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsum1 : Summable (fun ξ : Fin d → ℤ =>
      ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2) :=
    (hasSum_sq_torusFourierCoeff _).summable
  have hsum2 : Summable (fun ξ : Fin d → ℤ =>
      ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[n] φ))) ξ‖ ^ 2) :=
    (hasSum_sq_torusFourierCoeff _).summable
  have hdom : Summable (fun ξ : Fin d → ℤ =>
      (2 : ℝ) ^ (2 * n) *
        (‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2 +
          ‖torusFourierCoeff
            (Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[n] φ))) ξ‖ ^ 2)) :=
    (hsum1.add hsum2).mul_left ((2 : ℝ) ^ (2 * n))
  refine Summable.of_nonneg_of_le (fun ξ => mul_nonneg (fourierWeight_pos s ξ).le (sq_nonneg _))
    (fun ξ => ?_) hdom
  let r : ℝ := ∑ i : Fin d, (ξ i : ℝ) ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i : ℝ)
  have hw_mono : fourierWeight s ξ ≤ fourierWeight (2 * (n : ℝ)) ξ := fourierWeight_mono hs_le ξ
  have hw_nat : fourierWeight (2 * (n : ℝ)) ξ = (1 + r) ^ (2 * n) := by
    rw [fourierWeight, ← Real.rpow_natCast (1 + r) (2 * n)]
    congr 1
    push_cast
    ring
  have h4pi : r ^ (2 * n) ≤ (4 * Real.pi ^ 2 * r) ^ (2 * n) :=
    pow_le_pow_left₀ hr (le_mul_of_one_le_left hr one_le_four_pi_sq) (2 * n)
  have hpow : (1 + r) ^ (2 * n) ≤ 2 ^ (2 * n) * (1 + (4 * Real.pi ^ 2 * r) ^ (2 * n)) :=
    (one_add_pow_le_two_pow hr (2 * n)).trans
      (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
  have hlap_norm :
      ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[n] φ))) ξ‖ ^ 2 =
        (4 * Real.pi ^ 2 * r) ^ (2 * n) *
          ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2 := by
    rw [torusFourierCoeff_iterate_smoothPeriodicLaplacian, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm n 2, (even_two_mul n).neg_pow]
  rw [hlap_norm]
  calc fourierWeight s ξ * ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2
      ≤ (1 + r) ^ (2 * n) * ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hw_mono.trans_eq hw_nat) (sq_nonneg _)
    _ ≤ (2 ^ (2 * n) * (1 + (4 * Real.pi ^ 2 * r) ^ (2 * n))) *
          ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = 2 ^ (2 * n) * (‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2 +
          (4 * Real.pi ^ 2 * r) ^ (2 * n) *
            ‖torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ‖ ^ 2) := by ring

/-- Embed a `SmoothPeriodic d` function into `TorusHs d s` for any `s : ℝ`. -/
def smoothPeriodicToTorusHs {d : ℕ} (s : ℝ) (φ : SmoothPeriodic d) : TorusHs d s :=
  ⟨Torus.value (Torus.ofSmooth 2 φ), memTorusHs_smoothPeriodic s φ⟩

/-- Identification of `polyharmonicOp` with `σ(I + Δ^{2k})` on `SmoothPeriodic d` in `L²(𝕋ᵈ)`:
`(polyharmonicOp d σ k s hσ hk hs (smoothPeriodicToTorusHs _ φ)).toL2 =
  σ • (φ + smoothPeriodicLaplacian^[2 * k] φ)`. -/
theorem polyharmonicOp_smoothPeriodic {d : ℕ} {σ s : ℝ} {k : ℕ}
    (hσ : 0 < σ) (hk : 1 ≤ k) (hs : 0 ≤ s) (φ : SmoothPeriodic d) :
    (polyharmonicOp d σ k s hσ hk hs (smoothPeriodicToTorusHs (s + 4 * (k : ℝ)) φ)).toL2 =
      σ • (Torus.value (Torus.ofSmooth 2 φ) +
        Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[2 * k] φ))) := by
  refine torusFourierCoeff_injective (funext fun ξ => ?_)
  rw [torusFourierCoeff_polyharmonicOp, torusFourierCoeff_smul, torusFourierCoeff_add,
    torusFourierCoeff_iterate_smoothPeriodicLaplacian]
  have heven : (-(4 * Real.pi ^ 2 * ∑ i : Fin d, (ξ i : ℝ) ^ 2)) ^ (2 * k) =
      (4 * Real.pi ^ 2 * ∑ i : Fin d, (ξ i : ℝ) ^ 2) ^ (2 * k) :=
    (even_two_mul k).neg_pow _
  change ((polyharmonicSymbol σ k ξ : ℝ) : ℂ) *
      torusFourierCoeff (Torus.value (Torus.ofSmooth 2 φ)) ξ = _
  rw [polyharmonicSymbol, heven]
  push_cast
  ring

/-- Almost-everywhere pointwise identification of `polyharmonicOp` on `SmoothPeriodic d` with
Mathlib's iterated Euclidean Laplacian `σ * (φ + Δ^[2 * k] φ)`. -/
theorem polyharmonicOp_smoothPeriodic_ae {d : ℕ} {σ s : ℝ} {k : ℕ}
    (hσ : 0 < σ) (hk : 1 ≤ k) (hs : 0 ≤ s) (φ : SmoothPeriodic d) :
    ((polyharmonicOp d σ k s hσ hk hs (smoothPeriodicToTorusHs (s + 4 * (k : ℝ)) φ)).toL2 :
        UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun t => σ * (φ.toFun (torusSection d t) +
        (Δ^[2 * k] φ.toFun) (torusSection d t)) := by
  have h1 := polyharmonicOp_smoothPeriodic hσ hk hs φ
  have hae : (σ • (Torus.value (Torus.ofSmooth 2 φ) +
        Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[2 * k] φ))) :
        Lp ℝ 2 (torusMeasure d)) =ᵐ[torusMeasure d]
      fun t => σ * (φ.toTorus t + (smoothPeriodicLaplacian^[2 * k] φ).toTorus t) := by
    filter_upwards [Lp.coeFn_smul σ (Torus.value (Torus.ofSmooth 2 φ) +
        Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[2 * k] φ))),
      Lp.coeFn_add (Torus.value (Torus.ofSmooth 2 φ))
        (Torus.value (Torus.ofSmooth 2 (smoothPeriodicLaplacian^[2 * k] φ))),
      Torus.value_ofSmooth 2 φ,
      Torus.value_ofSmooth 2 (smoothPeriodicLaplacian^[2 * k] φ)] with t ht1 ht2 ht3 ht4
    rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, Pi.add_apply, ht3, ht4]
  rw [h1]
  refine hae.trans (Eventually.of_forall fun t => ?_)
  simp only [SmoothPeriodic.toTorus, smoothPeriodicLaplacian_iterate_toFun]

end

end PDEBase.Elliptic
