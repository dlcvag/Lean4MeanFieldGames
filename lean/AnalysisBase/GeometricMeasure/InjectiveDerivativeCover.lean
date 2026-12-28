/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.InjectiveDerivativePieces

/-!
# The sets `E(c, T, i)` cover `{Df exists, Jf > 0}` (Lemma 3.3, step 4)

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), proof of
Lemma 3.3 (p. 118), step 4: if `Df(b)` exists with `Jf(b) > 0`, write `Df(b) = O ∘ S` (polar
decomposition, `S` symmetric and invertible), choose a symmetric automorphism `T` from a countable
dense family close to `S`, and then a centre `c` from a countable dense set and a radius `1/i`
from the differentiability of `f` at `b`: then `b ∈ E(c, T, i)`.

The countable dense family of symmetric automorphisms is a countable dense subset of the set
`symInj n` of symmetric injective operators of `ℝⁿ`, in the (second countable) space of operators.
-/

open MeasureTheory Metric Set Module Filter
open scoped NNReal Topology

namespace AnalysisBase.GeometricMeasure

variable {n m : ℕ}

local notation "𝔼ⁿ" => EuclideanSpace ℝ (Fin n)
local notation "𝔼ᵐ" => EuclideanSpace ℝ (Fin m)

/-- The symmetric injective operators of `ℝⁿ` (these are the symmetric automorphisms). -/
def symInj (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  {A | (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric ∧
    Function.Injective A}

/-- An injective operator of `ℝⁿ` is an automorphism. -/
theorem exists_equiv_of_injective (A : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) (hA : Function.Injective A) :
    ∃ T : 𝔼ⁿ ≃L[ℝ] 𝔼ⁿ, ∀ v, T v = A v :=
  ⟨(LinearEquiv.ofInjectiveEndo (A : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ) hA).toContinuousLinearEquiv, fun _ => rfl⟩

/-- The constants of the book's step 1: `t⁻¹ + ε ≤ a < 1 < b ≤ t - ε`, `ε > 0`. -/
theorem exists_pieceConstants {t : ℝ≥0} (ht : 1 < t) :
    ∃ a b ε : ℝ, 0 < ε ∧ 0 < a ∧ a < 1 ∧ 1 < b ∧ (t : ℝ)⁻¹ + ε ≤ a ∧ b + ε ≤ t := by
  have ht' : (1 : ℝ) < t := by exact_mod_cast ht
  have h0 : 0 < (t : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have h1 : (t : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht'
  refine ⟨(1 + (t : ℝ)⁻¹) / 2, (1 + t) / 2, min ((1 - (t : ℝ)⁻¹) / 2) ((t - 1) / 2),
    lt_min (by linarith) (by linarith), by linarith, by linarith, by linarith, ?_, ?_⟩
  · have := min_le_left ((1 - (t : ℝ)⁻¹) / 2) ((t - 1) / 2)
    linarith
  · have := min_le_right ((1 - (t : ℝ)⁻¹) / 2) ((t - 1) / 2)
    linarith

private theorem norm_le_mul_of_antilipschitz {A : 𝔼ⁿ →L[ℝ] 𝔼ⁿ} {K : ℝ≥0}
    (hK : AntilipschitzWith K A) (v : 𝔼ⁿ) : ‖v‖ ≤ K * ‖A v‖ := by
  simpa using hK.le_mul_dist v 0

/-- **Cover** (book's step 4): every point `x` where `Df(x)` exists and `Jf(x) > 0` lies in some
`E(c, T, 1/(i+1))`, with `c` in a dense set `C` and `T` in a dense subset `𝒞` of `symInj n`. -/
theorem exists_mem_derivPiece (f : 𝔼ⁿ → 𝔼ᵐ) (hnm : n ≤ m) {a b ε : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (ha1 : a < 1) (hb : 1 < b) {C : Set 𝔼ⁿ} (hC : Dense C) {𝒞 : Set (symInj n)} (h𝒞 : Dense 𝒞)
    {x : 𝔼ⁿ} (hx : DifferentiableAt ℝ f x)
    (hJ : 0 < (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet) :
    ∃ c ∈ C, ∃ A ∈ 𝒞, ∃ i : ℕ, x ∈ derivPiece f a b ε (1 / ((i : ℝ) + 1)) c (A : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) := by
  set L : 𝔼ⁿ →L[ℝ] 𝔼ᵐ := fderiv ℝ f x with hLdef
  have hLinj : Function.Injective (L : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ) :=
    ((LinearMap.normDet_ne_zero_tfae (L : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ)).out 1 5).1 hJ.ne'
  have hdim : finrank ℝ 𝔼ⁿ ≤ finrank ℝ 𝔼ᵐ := by simpa using hnm
  obtain ⟨S, hS, hSinj, hSn⟩ := exists_symmetric_injective_norm_eq (L : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ) hdim hLinj
  obtain ⟨K, hKpos, hK⟩ :=
    (S : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hSinj)
  have hKpos' : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hSn' : ∀ v, ‖S v‖ = ‖L v‖ := hSn
  -- the margin `η`
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ a * (1 + η) ≤ 1 ∧ 1 ≤ (1 - η) * b := by
    refine ⟨min (1 - a) ((b - 1) / b), lt_min (by linarith) (div_pos (by linarith) (by linarith)),
      ?_, ?_⟩
    · have := min_le_left (1 - a) ((b - 1) / b)
      nlinarith
    · have h := min_le_right (1 - a) ((b - 1) / b)
      have : min (1 - a) ((b - 1) / b) * b ≤ b - 1 := by
        calc min (1 - a) ((b - 1) / b) * b ≤ (b - 1) / b * b :=
              mul_le_mul_of_nonneg_right h (by linarith)
          _ = b - 1 := by field_simp
      nlinarith
  -- a symmetric automorphism `T` close to `S`
  have hδ : 0 < η / K := div_pos hη hKpos'
  obtain ⟨A, hA𝒞, hdist⟩ := h𝒞.exists_dist_lt (⟨S, hS, hSinj⟩ : symInj n) hδ
  have hSA : ‖(S : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) - (A : 𝔼ⁿ →L[ℝ] 𝔼ⁿ)‖ < η / K := by
    rw [← dist_eq_norm]; exact hdist
  have hAS : ∀ v, |‖A.1 v‖ - ‖S v‖| ≤ η * ‖S v‖ := by
    intro v
    have h1 : ‖A.1 v - S v‖ ≤ η / K * ‖v‖ := by
      calc ‖A.1 v - S v‖ = ‖(S - A.1) v‖ := by rw [← norm_neg]; simp
        _ ≤ ‖S - A.1‖ * ‖v‖ := (S - A.1).le_opNorm v
        _ ≤ η / K * ‖v‖ := by gcongr
    have h2 : ‖v‖ ≤ K * ‖S v‖ := norm_le_mul_of_antilipschitz hK v
    calc |‖A.1 v‖ - ‖S v‖| ≤ ‖A.1 v - S v‖ := abs_norm_sub_norm_le _ _
      _ ≤ η / K * ‖v‖ := h1
      _ ≤ η / K * (K * ‖S v‖) := by gcongr
      _ = η * ‖S v‖ := by field_simp
  have hstar : ∀ v, a * ‖A.1 v‖ ≤ ‖L v‖ ∧ ‖L v‖ ≤ b * ‖A.1 v‖ := by
    intro v
    have h := abs_le.1 (hAS v)
    have hSv : 0 ≤ ‖S v‖ := norm_nonneg _
    rw [← hSn' v]
    constructor
    · nlinarith [mul_nonneg hSv hη.le]
    · nlinarith [mul_nonneg hSv hη.le]
  -- the differentiability estimate
  obtain ⟨K', hK'pos, hK'⟩ :=
    (A.1 : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 A.2.2)
  have hK'pos' : (0 : ℝ) < K' := by exact_mod_cast hK'pos
  have hθ : 0 < ε / K' := div_pos hε hK'pos'
  have hev := (hx.hasFDerivAt.isLittleO.def hθ)
  obtain ⟨ρ, hρ, hρx⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos hρ)
  have hr : 0 < 1 / ((i : ℝ) + 1) := by positivity
  obtain ⟨c, hcC, hxc⟩ := hC.exists_dist_lt x hr
  refine ⟨c, hcC, A, hA𝒞, i, hx, hJ, hxc, hstar, fun y hy => ?_⟩
  have hyρ : dist y x < ρ := by linarith
  have h1 := hρx hyρ
  have h2 : ‖y - x‖ ≤ K' * ‖A.1 (y - x)‖ := norm_le_mul_of_antilipschitz hK' (y - x)
  calc ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε / K' * ‖y - x‖ := by simpa using h1
    _ ≤ ε / K' * (K' * ‖A.1 (y - x)‖) := by gcongr
    _ = ε * ‖A.1 (y - x)‖ := by field_simp

end AnalysisBase.GeometricMeasure
