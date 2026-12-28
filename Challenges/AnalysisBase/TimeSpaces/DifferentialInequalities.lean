/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Differential and integral inequalities for a priori bounds

Non-autonomous linear Grönwall, sublinear and iterated time-weighted differential inequalities,
and short-time superlinear Bernoulli/Bihari differential and integral inequalities on `[0, T]`.
-/

open MeasureTheory Set

namespace AnalysisBase.TimeSpaces

theorem le_of_hasDerivWithinAt_mul_add {y y' w : ℝ → ℝ} {T D : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ w t * y t + D) :
    ∀ t ∈ Icc 0 T, y t ≤ (y 0 + D * t) * Real.exp (∫ s in 0..t, w s) := by
  sorry

theorem le_of_hasDerivWithinAt_rpow_le_of_le_one {y y' : ℝ → ℝ} {T C D a : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ C * (y t) ^ a + D) :
    ∀ t ∈ Icc 0 T, y t ≤ (y 0 + (C + D) * t) * Real.exp (C * t) := by
  sorry

theorem le_of_hasDerivWithinAt_one_add_mul_rpow {y y₀ y' w : ℝ → ℝ} {T C M θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hw_int : IntegrableOn w (Icc 0 T)) (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hy₀_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y₀ t) (hy₀_le : ∀ t ∈ Icc 0 T, y₀ t ≤ M)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ C * (1 + w t * (y₀ t) ^ θ)) :
    ∀ τ ∈ Icc 0 T, y τ ≤ y 0 + C * τ + C * M ^ θ * ∫ t in 0..τ, w t := by
  sorry

theorem iterated_le_of_hasDerivWithinAt_one_add_mul_rpow {T θ : ℝ} {M C : ℕ → ℝ}
    (hT : 0 ≤ T) (hθ : 1 < θ) (hM : ∀ k, 0 ≤ M k) (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    ∃ K ≥ 0, ∀ (y y' : ℕ → ℝ → ℝ) (w : ℝ → ℝ),
      IntegrableOn w (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 0 ≤ w t) →
      (∀ k < n, ∀ t ∈ Icc 0 T, 0 ≤ y k t) →
      (∀ t ∈ Icc 0 T, y 0 t ≤ M 0) →
      (∀ k < n, y (k + 1) 0 ≤ M (k + 1)) →
      (∀ k < n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y (k + 1)) (y' (k + 1) t) (Icc 0 T) t) →
      (∀ k < n, ∀ t ∈ Icc 0 T, y' (k + 1) t ≤ C k * (1 + w t * (y k t) ^ θ)) →
      ∀ τ ∈ Icc 0 T,
        y n τ ≤ K * (1 + (∫ t in 0..T, w t) ^ ((θ ^ n - 1) / (θ - 1))) := by
  sorry

theorem iterated_le_of_hasDerivWithinAt_const_mul_rpow {T r θ : ℝ} {M C : ℕ → ℝ}
    (hT : 0 ≤ T) (hr : 0 < r) (hθ : 1 < θ)
    (hM : ∀ k, 0 ≤ M k) (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    ∃ K ≥ 0, ∀ (y y' : ℕ → ℝ → ℝ) (B : ℝ),
      0 ≤ B →
      (∀ k < n, ∀ t ∈ Icc 0 T, 0 ≤ y k t) →
      (∀ t ∈ Icc 0 T, y 0 t ≤ M 0) →
      (∀ k < n, y (k + 1) 0 ≤ M (k + 1)) →
      (∀ k < n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y (k + 1)) (y' (k + 1) t) (Icc 0 T) t) →
      (∀ k < n, ∀ t ∈ Icc 0 T, y' (k + 1) t ≤ C k + C k * B ^ r * (y k t) ^ θ) →
      ∀ τ ∈ Icc 0 T, y n τ ≤ K * (1 + B ^ (r * ((θ ^ n - 1) / (θ - 1)))) := by
  sorry

theorem le_of_hasDerivWithinAt_one_add_rpow_short_time {H H' : ℝ → ℝ} {T C β : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hβ : 1 < β)
    (hH_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ H t)
    (hH_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (H' t) (Icc 0 T) t)
    (hH_le : ∀ t ∈ Icc 0 T, H' t ≤ C * (1 + H t) ^ β) :
    let t₁ := (1 + H 0) ^ (1 - β) / ((β - 1) * C)
    0 < t₁ ∧ ∀ t ∈ Icc 0 T, t < t₁ →
      1 + H t ≤ 1 / (((β - 1) * C) ^ (1 / (β - 1)) * (t₁ - t) ^ (1 / (β - 1))) := by
  sorry

theorem le_of_hasDerivWithinAt_rpow_le_short_time {y y' : ℝ → ℝ} {T C a : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (ha : 1 < a)
    (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ C * (y t) ^ a + C) :
    let t₁ := (1 + y 0) ^ (1 - a) / ((a - 1) * C)
    0 < t₁ ∧ ∀ t ∈ Icc 0 T, t < t₁ →
      y t ≤ 1 / (((a - 1) * C) ^ (1 / (a - 1)) * (t₁ - t) ^ (1 / (a - 1))) - 1 := by
  sorry

theorem le_of_integral_rpow_le_short_time {h : ℝ → ℝ} {T C β : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hβ : 1 < β)
    (hh_cont : ContinuousOn h (Icc 0 T)) (hh_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ h t)
    (hh_le : ∀ t ∈ Icc 0 T, h t ≤ C + C * ∫ s in 0..t, (h s) ^ β) :
    let t₁ := 1 / ((β - 1) * C ^ β)
    0 < t₁ ∧ ∀ t ∈ Icc 0 T, t < t₁ →
      h t ≤ 1 / (((β - 1) * C) ^ (1 / (β - 1)) * (t₁ - t) ^ (1 / (β - 1))) := by
  sorry

end AnalysisBase.TimeSpaces
