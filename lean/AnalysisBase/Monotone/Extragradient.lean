/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Extragradient and dual extrapolation in a Hilbert space

Convergence estimates for the extragradient method for a Lipschitz operator `v` on a real inner
product space `K`, through the dual extrapolation inequality of Antonakopoulos et al.

* `AnalysisBase.Monotone.Extragradient.dual_extrapolation`: the telescoping inequality for
  sequences with positive nonincreasing steps `γ i`.
* `AnalysisBase.Monotone.Extragradient.egSeq`, `egMidSeq`: the constant-step iterates
  `α (i + 1) = α i - γ • v (α i - γ • v (α i))` and their midpoints.
* `AnalysisBase.Monotone.Extragradient.ergodic_sum_le`: the regret bound for `γ * L ≤ 1`.
* `AnalysisBase.Monotone.Extragradient.ergodic_rate`: the `O(1 / n)` rate for averages of `Φ` at
  the midpoints, and summability of the residual energy.
* `AnalysisBase.Monotone.Extragradient.linear_convergence`: linear convergence of the iterates
  for `0 < γ < 1 / L` under strong monotonicity, and the `o(1 / n)` decay of the midpoints.
* `AnalysisBase.Monotone.Extragradient.boundary_step_no_last_iterate`: at `γ = 1 / L` the
  last iterate may fail to converge, for `v = id`.

Source: the Hilbert-space part of a formalization of Meynard, "Extragradient methods for mean
field games of controls and mean field type FBSDEs" (arXiv:2602.14621), repaired onto Mathlib.
The theorems are also stated for sequences `α` that satisfy the recursion, which is how the
challenge states them, without new definitions.
-/

open Filter Finset Topology
open scoped BigOperators InnerProductSpace

namespace AnalysisBase.Monotone.Extragradient

section Lemma12

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private lemma dual_extrapolation_step {X Xmid Y V Vmid Ynext Xnext x : K} {γ γNext : ℝ}
    (hγ : 0 < γ) (hγNext : 0 < γNext) (hdec : γNext ≤ γ)
    (hY : Y = γ⁻¹ • X)
    (hXmid : Xmid = X - γ • V)
    (hYnext : Ynext = Y - Vmid)
    (hXnext : Xnext = γNext • Ynext) :
    2 * ⟪Vmid, Xmid - x⟫_ℝ ≤
      (‖x - X‖ ^ 2 / γ - ‖x - Xnext‖ ^ 2 / γNext) +
        (γNext⁻¹ - γ⁻¹) * ‖x‖ ^ 2 +
        (γ * ‖Vmid - V‖ ^ 2 - γ⁻¹ * ‖Xmid - X‖ ^ 2) := by
  have hXY : X = γ • Y := by
    rw [hY, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  have hXmid_sub : Xmid - X = -(γ • V) := by
    rw [hXmid, sub_sub_cancel_left]
  have hnorm_Xmid : ‖Xmid - X‖ ^ 2 = γ ^ 2 * ‖V‖ ^ 2 := by
    rw [hXmid_sub, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hLHS : 2 * ⟪Vmid, Xmid - x⟫_ℝ =
      2 * ⟪Vmid, X⟫_ℝ - 2 * ⟪Vmid, x⟫_ℝ - 2 * γ * ⟪Vmid, V⟫_ℝ := by
    have h1 : Xmid - x = (X - x) - γ • V := by rw [hXmid]; abel
    rw [h1, inner_sub_right, inner_sub_right, inner_smul_right]
    ring
  have hVmid_X : ⟪Vmid, X⟫_ℝ = γ * ⟪Vmid, Y⟫_ℝ := by
    rw [hXY, inner_smul_right]
  have hVmid_norm : γ * ‖Vmid - V‖ ^ 2 - γ⁻¹ * ‖Xmid - X‖ ^ 2 =
      γ * ‖Vmid‖ ^ 2 - 2 * γ * ⟪Vmid, V⟫_ℝ := by
    rw [hnorm_Xmid, norm_sub_sq_real]
    field_simp [hγ.ne']
    ring
  have hinner : ⟪x, Y⟫_ℝ - ⟪x, Ynext⟫_ℝ = ⟪Vmid, x⟫_ℝ := by
    rw [← inner_sub_right, hYnext, sub_sub_cancel, real_inner_comm]
  have hnorm1 : ‖x - X‖ ^ 2 / γ =
      ‖x‖ ^ 2 / γ - 2 * ⟪x, Y⟫_ℝ + γ * ‖Y‖ ^ 2 := by
    rw [norm_sub_sq_real, hXY, norm_smul, Real.norm_of_nonneg hγ.le, inner_smul_right]
    field_simp [hγ.ne']
  have hnorm2 : ‖x - Xnext‖ ^ 2 / γNext =
      ‖x‖ ^ 2 / γNext - 2 * ⟪x, Ynext⟫_ℝ + γNext * ‖Ynext‖ ^ 2 := by
    rw [norm_sub_sq_real, hXnext, norm_smul, Real.norm_of_nonneg hγNext.le, inner_smul_right]
    field_simp [hγNext.ne']
  have hdiff_x : ‖x - X‖ ^ 2 / γ - ‖x - Xnext‖ ^ 2 / γNext + (γNext⁻¹ - γ⁻¹) * ‖x‖ ^ 2 =
      -2 * ⟪Vmid, x⟫_ℝ + γ * ‖Y‖ ^ 2 - γNext * ‖Ynext‖ ^ 2 := by
    rw [hnorm1, hnorm2, div_eq_mul_inv, div_eq_mul_inv]
    linarith [hinner]
  have hYnext_sq : γNext * ‖Ynext‖ ^ 2 ≤ γ * ‖Ynext‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hdec (sq_nonneg _)
  have hY_sq : γ * ‖Y‖ ^ 2 - γ * ‖Ynext‖ ^ 2 =
      2 * γ * ⟪Vmid, Y⟫_ℝ - γ * ‖Vmid‖ ^ 2 := by
    rw [hYnext, norm_sub_sq_real, real_inner_comm Y Vmid]
    ring
  linarith [hLHS, hVmid_X, hVmid_norm, hdiff_x, hYnext_sq, hY_sq]

/-- Dual extrapolation inequality (0-indexed form of the target): for sequences
`X, Xmid, Y, V, Vmid : ℕ → K` and a positive nonincreasing step-size sequence `γ : ℕ → ℝ`
with `Y 0 = (γ 0)⁻¹ • X 0`, `Xmid i = X i - γ i • V i`, `Y (i + 1) = Y i - Vmid i`, and
`X (i + 1) = γ (i + 1) • Y (i + 1)`, every `x : K` and `n : ℕ` satisfy
```
2 * ∑ i ∈ Finset.range n, ⟪Vmid i, Xmid i - x⟫_ℝ ≤
  ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
    ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2).
``` -/
theorem dual_extrapolation_aux
    (X Xmid Y V Vmid : ℕ → K) (γ : ℕ → ℝ)
    (hγ_pos : ∀ i, 0 < γ i)
    (hγ_antitone : ∀ i, γ (i + 1) ≤ γ i)
    (hY₀ : Y 0 = (γ 0)⁻¹ • X 0)
    (hXmid : ∀ i, Xmid i = X i - γ i • V i)
    (hY_succ : ∀ i, Y (i + 1) = Y i - Vmid i)
    (hX_succ : ∀ i, X (i + 1) = γ (i + 1) • Y (i + 1))
    (x : K) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, ⟪Vmid i, Xmid i - x⟫_ℝ ≤
      ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
        ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) := by
  have hY_eq : ∀ i, Y i = (γ i)⁻¹ • X i := by
    intro i
    cases i with
    | zero => exact hY₀
    | succ k =>
      rw [hX_succ k, smul_smul, inv_mul_cancel₀ (hγ_pos (k + 1)).ne', one_smul]
  have hstep : ∀ i,
      2 * ⟪Vmid i, Xmid i - x⟫_ℝ ≤
        (‖x - X i‖ ^ 2 / γ i - ‖x - X (i + 1)‖ ^ 2 / γ (i + 1)) +
          ((γ (i + 1))⁻¹ - (γ i)⁻¹) * ‖x‖ ^ 2 +
          (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) := by
    intro i
    exact dual_extrapolation_step (hγ_pos i) (hγ_pos (i + 1)) (hγ_antitone i) (hY_eq i)
      (hXmid i) (hY_succ i) (hX_succ i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦ hstep i
  have ht1 : ∑ i ∈ Finset.range n,
      (‖x - X i‖ ^ 2 / γ i - ‖x - X (i + 1)‖ ^ 2 / γ (i + 1)) =
      ‖x - X 0‖ ^ 2 / γ 0 - ‖x - X n‖ ^ 2 / γ n := by
    rw [Finset.sum_range_sub' (fun i ↦ ‖x - X i‖ ^ 2 / γ i) n]
  have ht2 : ∑ i ∈ Finset.range n, ((γ (i + 1))⁻¹ - (γ i)⁻¹) * ‖x‖ ^ 2 =
      ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 := by
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun i ↦ (γ i)⁻¹) n]
  have hdrop : 0 ≤ ‖x - X n‖ ^ 2 / γ n := div_nonneg (sq_nonneg _) (hγ_pos n).le
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ Finset.range n, 2 * ⟪Vmid i, Xmid i - x⟫_ℝ
      ≤ ∑ i ∈ Finset.range n,
          ((‖x - X i‖ ^ 2 / γ i - ‖x - X (i + 1)‖ ^ 2 / γ (i + 1)) +
            ((γ (i + 1))⁻¹ - (γ i)⁻¹) * ‖x‖ ^ 2 +
            (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2)) := hsum
    _ = (‖x - X 0‖ ^ 2 / γ 0 - ‖x - X n‖ ^ 2 / γ n) +
          ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
          ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ht1, ht2]
    _ ≤ ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
          ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) := by
        linarith

private lemma sum_range_shift_eq_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.Icc 1 n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp [Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
    ring

/-- **Dual extrapolation inequality (1-indexed)**: for `n ≥ 1` and
1-indexed sequences starting at `Y 1 = (γ 1)⁻¹ • X 1`, the inequality holds verbatim over
`i ∈ Finset.Icc 1 n`. -/
theorem dual_extrapolation_one_indexed
    (X Xmid Y V Vmid : ℕ → K) (γ : ℕ → ℝ)
    (hγ_pos : ∀ i, 0 < γ i)
    (hγ_antitone : ∀ i, γ (i + 1) ≤ γ i)
    (hY₁ : Y 1 = (γ 1)⁻¹ • X 1)
    (hXmid : ∀ i, Xmid i = X i - γ i • V i)
    (hY_succ : ∀ i, Y (i + 1) = Y i - Vmid i)
    (hX_succ : ∀ i, X (i + 1) = γ (i + 1) • Y (i + 1))
    (x : K) (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, ⟪Vmid i, Xmid i - x⟫_ℝ ≤
      ‖x - X 1‖ ^ 2 / γ 1 + ((γ (n + 1))⁻¹ - (γ 1)⁻¹) * ‖x‖ ^ 2 +
        ∑ i ∈ Finset.Icc 1 n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) := by
  have h0 := dual_extrapolation_aux
    (fun i ↦ X (i + 1)) (fun i ↦ Xmid (i + 1)) (fun i ↦ Y (i + 1))
    (fun i ↦ V (i + 1)) (fun i ↦ Vmid (i + 1)) (fun i ↦ γ (i + 1))
    (fun i ↦ hγ_pos (i + 1)) (fun i ↦ hγ_antitone (i + 1))
    (by simpa using hY₁) (fun i ↦ hXmid (i + 1)) (fun i ↦ hY_succ (i + 1))
    (fun i ↦ hX_succ (i + 1)) x n
  have hA := sum_range_shift_eq_Icc (fun i ↦ ⟪Vmid i, Xmid i - x⟫_ℝ) n
  have hB := sum_range_shift_eq_Icc
    (fun i ↦ γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) n
  simpa only [hA, hB] using h0


end Lemma12

section ExtragradientEngine

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Extragradient outer iterate sequence `α_0, α_1, ...` for operator `v : K → K` and step
`γ : ℝ`: `α_{n+1} = α_n - γ • v (α_n - γ • v α_n)`. -/
def egSeq (v : K → K) (γ : ℝ) (α₀ : K) : ℕ → K
  | 0 => α₀
  | n + 1 => egSeq v γ α₀ n - γ • v (egSeq v γ α₀ n - γ • v (egSeq v γ α₀ n))

/-- Extragradient midpoint sequence `α_{n+1/2} = α_n - γ • v (α_n)`. -/
def egMidSeq (v : K → K) (γ : ℝ) (α₀ : K) (n : ℕ) : K :=
  egSeq v γ α₀ n - γ • v (egSeq v γ α₀ n)

/-- Ergodic average `ᾱ_n = (1 / n) ∑_{i=0}^{n-1} α_{i+1/2}` (with `0` for `n = 0`). -/
theorem egSeq_zero (v : K → K) (γ : ℝ) (α₀ : K) :
    egSeq v γ α₀ 0 = α₀ := rfl

theorem egSeq_succ (v : K → K) (γ : ℝ) (α₀ : K) (n : ℕ) :
    egSeq v γ α₀ (n + 1) = egSeq v γ α₀ n - γ • v (egMidSeq v γ α₀ n) := rfl

theorem egMidSeq_def (v : K → K) (γ : ℝ) (α₀ : K) (n : ℕ) :
    egMidSeq v γ α₀ n = egSeq v γ α₀ n - γ • v (egSeq v γ α₀ n) := rfl

/-- Constant-step specialization of the dual extrapolation inequality for `v` Lipschitz with
constant `L` and
`0 < γ`, `γ * L ≤ 1`. -/
theorem ergodic_sum_le_egSeq {v : K → K} {L γ : ℝ} (hγ : 0 < γ)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1)
    (α₀ x : K) (n : ℕ) :
    ∑ i ∈ Finset.range n, ⟪v (egMidSeq v γ α₀ i), egMidSeq v γ α₀ i - x⟫_ℝ ≤
      ‖x - α₀‖ ^ 2 / (2 * γ) := by
  let Y : ℕ → K := fun i ↦ γ⁻¹ • egSeq v γ α₀ i
  have hlem := dual_extrapolation_aux
    (egSeq v γ α₀) (egMidSeq v γ α₀) Y (fun i ↦ v (egSeq v γ α₀ i))
    (fun i ↦ v (egMidSeq v γ α₀ i)) (fun _ ↦ γ)
    (fun _ ↦ hγ) (fun _ ↦ le_rfl) rfl
    (fun _ ↦ rfl)
    (fun i ↦ by
      dsimp only [Y]
      rw [egSeq_succ, smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul])
    (fun i ↦ by
      dsimp only [Y]
      rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul])
    x n
  have hnonpos : ∑ i ∈ Finset.range n,
      (γ * ‖v (egMidSeq v γ α₀ i) - v (egSeq v γ α₀ i)‖ ^ 2 -
        γ⁻¹ * ‖egMidSeq v γ α₀ i - egSeq v γ α₀ i‖ ^ 2) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hzero : egMidSeq v γ α₀ i - egSeq v γ α₀ i = 0
    · have hveq : egMidSeq v γ α₀ i = egSeq v γ α₀ i := sub_eq_zero.mp hzero
      simp [hveq]
    · have hpos : 0 < ‖egMidSeq v γ α₀ i - egSeq v γ α₀ i‖ := norm_pos_iff.mpr hzero
      have h1 := hv_lip (egMidSeq v γ α₀ i) (egSeq v γ α₀ i)
      have hL_nn : 0 ≤ L := by
        have h0 : 0 ≤ L * ‖egMidSeq v γ α₀ i - egSeq v γ α₀ i‖ :=
          (norm_nonneg _).trans h1
        exact nonneg_of_mul_nonneg_left h0 hpos
      have h2 : ‖v (egMidSeq v γ α₀ i) - v (egSeq v γ α₀ i)‖ ^ 2 ≤
          L ^ 2 * ‖egMidSeq v γ α₀ i - egSeq v γ α₀ i‖ ^ 2 := by
        calc
          ‖v (egMidSeq v γ α₀ i) - v (egSeq v γ α₀ i)‖ ^ 2
            ≤ (L * ‖egMidSeq v γ α₀ i - egSeq v γ α₀ i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = L ^ 2 * ‖egMidSeq v γ α₀ i - egSeq v γ α₀ i‖ ^ 2 := by ring
      have hγL : γ * L ^ 2 ≤ γ⁻¹ := by
        have hsq1 : γ ^ 2 * L ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg hγ.le hL_nn, sq_nonneg (γ * L - 1)]
        have hdiv := div_le_div_of_nonneg_right hsq1 hγ.le
        calc
          γ * L ^ 2 = (γ ^ 2 * L ^ 2) / γ := by field_simp [hγ.ne']
          _ ≤ 1 / γ := hdiv
          _ = γ⁻¹ := one_div γ
      nlinarith [mul_le_mul_of_nonneg_right hγL (sq_nonneg ‖egMidSeq v γ α₀ i - egSeq v γ α₀ i‖)]
  have hsub : (γ⁻¹ - γ⁻¹) * ‖x‖ ^ 2 = 0 := by ring
  rw [hsub, add_zero] at hlem
  have h2 : 2 * ∑ i ∈ Finset.range n, ⟪v (egMidSeq v γ α₀ i), egMidSeq v γ α₀ i - x⟫_ℝ ≤
      ‖x - α₀‖ ^ 2 / γ := by
    simpa [egSeq_zero] using le_trans hlem (add_le_of_nonpos_right hnonpos)
  rw [show ‖x - α₀‖ ^ 2 / (2 * γ) = (‖x - α₀‖ ^ 2 / γ) / 2 by ring]
  linarith

/-- Abstract ergodic $O(1/n)$ convergence and `Summable` residual energy when `v` is strongly
monotone in the range of a map `Φ : K → E` (`c * ‖Φ x - Φ y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ`). -/
theorem ergodic_rate_egSeq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : K → K} {Φ : K → E} {L c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1)
    (hmono : ∀ x y : K, c * ‖Φ x - Φ y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)
    {α₀ αStar : K} (hvi : ∀ x : K, 0 ≤ ⟪v αStar, x - αStar⟫_ℝ) :
    (∀ n : ℕ, 0 < n →
      ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ (egMidSeq v γ α₀ i)) - Φ αStar‖ ^ 2 ≤
        ‖αStar - α₀‖ ^ 2 / (2 * γ * c * n)) ∧
    Summable (fun i : ℕ ↦ ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2) := by
  have hsum_bnd : ∀ n : ℕ,
      c * ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2 ≤
        ‖αStar - α₀‖ ^ 2 / (2 * γ) := by
    intro n
    have h1 := ergodic_sum_le_egSeq hγ hv_lip hstep α₀ αStar n
    have h2 : c * ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2 ≤
        ∑ i ∈ Finset.range n, ⟪v (egMidSeq v γ α₀ i), egMidSeq v γ α₀ i - αStar⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hm := hmono (egMidSeq v γ α₀ i) αStar
      have h0 := hvi (egMidSeq v γ α₀ i)
      rw [inner_sub_left] at hm
      linarith
    exact h2.trans h1
  refine ⟨?_, ?_⟩
  · intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have havg_eq : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ (egMidSeq v γ α₀ i)) - Φ αStar =
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    have hcs : ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2 ≤
        (n : ℝ) * ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2 := by
      have htri : ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ≤
          ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ := norm_sum_le _ _
      have hsq1 : ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2 ≤
          (∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖) ^ 2 ≤
          (n : ℝ) * ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
          (f := fun i ↦ ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖)
        simpa only [Finset.card_range] using h
      exact hsq1.trans hsq2
    rw [havg_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
    have hc_le : c * (n : ℝ) *
        ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2 ≤
        ‖αStar - α₀‖ ^ 2 / (2 * γ) := by
      have hstep1 : (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 *
          ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2) ≤
          ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2 := by
        calc
          (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 *
              ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2)
            ≤ (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 *
                ((n : ℝ) * ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2)) := by
              gcongr
          _ = ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2 := by
              field_simp [hn_pos.ne']
      calc
        c * (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2
          = c * ((n : ℝ) * ((n : ℝ)⁻¹ ^ 2 *
              ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2)) := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]; ring
        _ ≤ c * ∑ i ∈ Finset.range n, ‖Φ (egMidSeq v γ α₀ i) - Φ αStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hstep1 hc.le
        _ ≤ ‖αStar - α₀‖ ^ 2 / (2 * γ) := hsum_bnd n
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow] at hc_le
    rw [le_div_iff₀ (by positivity)]
    calc
      ((n : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2) *
          (2 * γ * c * n)
        = (2 * γ) * (c * (n : ℝ) *
            ((n : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ Finset.range n, (Φ (egMidSeq v γ α₀ i) - Φ αStar)‖ ^ 2)) := by
          ring
      _ ≤ (2 * γ) * (‖αStar - α₀‖ ^ 2 / (2 * γ)) :=
          mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = ‖αStar - α₀‖ ^ 2 := by field_simp [hγ.ne']
  · refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := ‖αStar - α₀‖ ^ 2 / (2 * γ * c)) fun n ↦ ?_
    rw [show ‖αStar - α₀‖ ^ 2 / (2 * γ * c) = (‖αStar - α₀‖ ^ 2 / (2 * γ)) / c by ring,
      le_div_iff₀ hc, mul_comm]
    exact hsum_bnd n

end ExtragradientEngine

section ExponentialConvergence

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private lemma sqrt_pow_eq {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (q ^ n) = (Real.sqrt q) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hq k), ih]
/-- **Sharp contraction for `0 < γ < 1 / L` (and descent for `γ ≤ 1 / L`)**: establishes
`‖α_{n+1} - α*‖^2 ≤ ‖α_n - α*‖^2 - 2γc‖α_{n+1/2} - α*‖^2 - (1 - γ^2 L^2)‖α_{n+1/2} - α_n‖^2`,
yielding linear convergence for all `0 < γ < 1 / L` and the `o(1 / n)` midpoint decay
`∀ C > 0, ∃ n₀, ∀ n ≥ n₀, ‖egMidSeq v γ α₀ n - α*‖^2 ≤ C / n`. -/
theorem linear_convergence_egSeq
    {v : K → K} {L c γ : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hmono : ∀ x y : K, c * ‖x - y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)
    {αStar : K} (hzero : v αStar = 0) :
    Real.sqrt (1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ (α₀ : K) (n : ℕ), ‖egSeq v γ α₀ n - αStar‖ ≤
        (Real.sqrt (1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2))) ^ n * ‖α₀ - αStar‖) ∧
      (∀ (α₀ : K) (C : ℝ), 0 < C →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ‖egMidSeq v γ α₀ n - αStar‖ ^ 2 ≤ C / (n : ℝ)) := by
  let κ : ℝ := min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2)
  have hγL_sq : γ ^ 2 * L ^ 2 < 1 := by
    have : 0 ≤ γ * L := mul_nonneg hγ.le hL
    nlinarith
  have hκ_pos : 0 < κ := lt_min (mul_pos hγ hc) (by linarith)
  have hκ_lt : κ < 1 := by
    have : (1 - γ ^ 2 * L ^ 2) / 2 < 1 := by nlinarith [sq_nonneg γ, sq_nonneg L]
    exact lt_of_le_of_lt (min_le_right _ _) this
  let q : ℝ := 1 - κ
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  let r : ℝ := Real.sqrt q
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hq_pos, Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hq_lt)⟩
  have hstep : ∀ u : K, ‖(u - γ • v (u - γ • v u)) - αStar‖ ^ 2 ≤ q * ‖u - αStar‖ ^ 2 := by
    intro u
    let um := u - γ • v u
    let u1 := u - γ • v um
    have hid : ‖u1 - αStar‖ ^ 2 - ‖u - αStar‖ ^ 2 =
        2 * ⟪u1 - u, um - αStar⟫_ℝ + ‖u1 - um‖ ^ 2 - ‖um - u‖ ^ 2 := by
      have h1 : ‖u1 - αStar‖ ^ 2 =
          ‖um - αStar‖ ^ 2 + 2 * ⟪u1 - um, um - αStar⟫_ℝ + ‖u1 - um‖ ^ 2 := by
        have h : u1 - αStar = (u1 - um) + (um - αStar) := by abel
        rw [h, norm_add_sq_real]
        ring
      have h2 : ‖u - αStar‖ ^ 2 =
          ‖um - αStar‖ ^ 2 + 2 * ⟪u - um, um - αStar⟫_ℝ + ‖um - u‖ ^ 2 := by
        have h : u - αStar = (u - um) + (um - αStar) := by abel
        rw [h, norm_add_sq_real, norm_sub_rev]
        ring
      have h3 : ⟪u1 - um, um - αStar⟫_ℝ - ⟪u - um, um - αStar⟫_ℝ = ⟪u1 - u, um - αStar⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      linarith
    have hu1_u : u1 - u = -(γ • v um) := by dsimp [u1]; abel
    have hu1_um : u1 - um = -(γ • (v um - v u)) := by
      dsimp [u1, um]; rw [smul_sub]; abel
    have hinner : ⟪u1 - u, um - αStar⟫_ℝ ≤ -(γ * c * ‖um - αStar‖ ^ 2) := by
      rw [hu1_u, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial]
      have hm := hmono um αStar
      rw [hzero, sub_zero] at hm
      nlinarith
    have hdiff : ‖u1 - um‖ ^ 2 ≤ γ ^ 2 * L ^ 2 * ‖um - u‖ ^ 2 := by
      rw [hu1_um, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
      have hl : ‖v um - v u‖ ^ 2 ≤ L ^ 2 * ‖um - u‖ ^ 2 := by
        have h := hv_lip um u
        calc
          ‖v um - v u‖ ^ 2 ≤ (L * ‖um - u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = L ^ 2 * ‖um - u‖ ^ 2 := by ring
      nlinarith [sq_nonneg γ]
    have htri : ‖u - αStar‖ ^ 2 ≤ 2 * ‖um - αStar‖ ^ 2 + 2 * ‖um - u‖ ^ 2 := by
      have hsplit : u - αStar = (um - αStar) - (um - u) := by abel
      rw [hsplit, norm_sub_sq_real]
      have hcs := abs_real_inner_le_norm (um - αStar) (um - u)
      have h2ab : 2 * ‖um - αStar‖ * ‖um - u‖ ≤ ‖um - αStar‖ ^ 2 + ‖um - u‖ ^ 2 := by
        nlinarith [sq_nonneg (‖um - αStar‖ - ‖um - u‖)]
      nlinarith [neg_le_abs (⟪um - αStar, um - u⟫_ℝ), hcs, h2ab]
    have hκ_le1 : κ ≤ γ * c := min_le_left _ _
    have hκ_le2 : 2 * κ ≤ 1 - γ ^ 2 * L ^ 2 := by
      have := min_le_right (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2)
      linarith
    have hκ_bnd : κ * ‖u - αStar‖ ^ 2 ≤
        2 * γ * c * ‖um - αStar‖ ^ 2 + (1 - γ ^ 2 * L ^ 2) * ‖um - u‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hκ_le1 (sq_nonneg ‖um - αStar‖),
        mul_le_mul_of_nonneg_right hκ_le2 (sq_nonneg ‖um - u‖),
        mul_le_mul_of_nonneg_left htri hκ_pos.le]
    linarith [hid, hinner, hdiff, hκ_bnd]
  have hrate : ∀ (α₀ : K) (n : ℕ), ‖egSeq v γ α₀ n - αStar‖ ≤ r ^ n * ‖α₀ - αStar‖ := by
    intro α₀ n
    have hsq : ∀ m : ℕ, ‖egSeq v γ α₀ m - αStar‖ ^ 2 ≤ q ^ m * ‖α₀ - αStar‖ ^ 2 := by
      intro m
      induction m with
      | zero => simp [egSeq_zero]
      | succ k ih =>
        rw [egSeq_succ]
        calc
          ‖egSeq v γ α₀ k - γ • v (egMidSeq v γ α₀ k) - αStar‖ ^ 2
            ≤ q * ‖egSeq v γ α₀ k - αStar‖ ^ 2 := hstep (egSeq v γ α₀ k)
          _ ≤ q * (q ^ k * ‖α₀ - αStar‖ ^ 2) := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ = q ^ (k + 1) * ‖α₀ - αStar‖ ^ 2 := by rw [pow_succ']; ring
    calc
      ‖egSeq v γ α₀ n - αStar‖ = Real.sqrt (‖egSeq v γ α₀ n - αStar‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (q ^ n * ‖α₀ - αStar‖ ^ 2) := Real.sqrt_le_sqrt (hsq n)
      _ = Real.sqrt (q ^ n) * Real.sqrt (‖α₀ - αStar‖ ^ 2) :=
        Real.sqrt_mul (pow_nonneg hq_pos.le n) _
      _ = r ^ n * ‖α₀ - αStar‖ := by
        rw [Real.sqrt_sq (norm_nonneg _), sqrt_pow_eq hq_pos.le]
  refine ⟨hr_mem, hrate, fun α₀ C hC ↦ ?_⟩
  have hmid_lip : ∀ n : ℕ,
      ‖egMidSeq v γ α₀ n - αStar‖ ≤ (1 + γ * L) * ‖egSeq v γ α₀ n - αStar‖ := by
    intro n
    have hsplit : egMidSeq v γ α₀ n - αStar =
        (egSeq v γ α₀ n - αStar) - γ • (v (egSeq v γ α₀ n) - v αStar) := by
      rw [egMidSeq_def, hzero, sub_zero]
      abel
    have htri := norm_sub_le (egSeq v γ α₀ n - αStar) (γ • (v (egSeq v γ α₀ n) - v αStar))
    rw [norm_smul, Real.norm_of_nonneg hγ.le] at htri
    have hl := hv_lip (egSeq v γ α₀ n) αStar
    calc
      ‖egMidSeq v γ α₀ n - αStar‖
        ≤ ‖egSeq v γ α₀ n - αStar‖ + γ * ‖v (egSeq v γ α₀ n) - v αStar‖ := by
          simpa [hsplit] using htri
      _ ≤ ‖egSeq v γ α₀ n - αStar‖ + γ * (L * ‖egSeq v γ α₀ n - αStar‖) := by gcongr
      _ = (1 + γ * L) * ‖egSeq v γ α₀ n - αStar‖ := by ring
  let M : ℝ := ((1 + γ * L) * ‖α₀ - αStar‖) ^ 2
  have hmid_decay : ∀ n : ℕ, ‖egMidSeq v γ α₀ n - αStar‖ ^ 2 ≤ M * q ^ n := by
    intro n
    have h1 : ‖egMidSeq v γ α₀ n - αStar‖ ≤ (1 + γ * L) * (r ^ n * ‖α₀ - αStar‖) :=
      (hmid_lip n).trans (mul_le_mul_of_nonneg_left (hrate α₀ n) (by positivity))
    calc
      ‖egMidSeq v γ α₀ n - αStar‖ ^ 2
        ≤ ((1 + γ * L) * ‖α₀ - αStar‖ * r ^ n) ^ 2 := by
          have : (1 + γ * L) * (r ^ n * ‖α₀ - αStar‖) =
              (1 + γ * L) * ‖α₀ - αStar‖ * r ^ n := by ring
          rw [← this]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = M * (r ^ 2) ^ n := by dsimp [M]; ring
      _ = M * q ^ n := by rw [Real.sq_sqrt hq_pos.le]
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) * (M * q ^ n)) atTop (𝓝 0) := by
    let δ : ℝ := r⁻¹ - 1
    have hδ_pos : 0 < δ := by
      rw [sub_pos, one_lt_inv₀ hr_mem.1]
      exact hr_mem.2
    have hr_inv : 1 + δ = r⁻¹ := by dsimp [δ]; ring
    have hnr_le : ∀ n : ℕ, (n : ℝ) * r ^ n ≤ δ⁻¹ := by
      intro n
      have hpow : 1 + (n : ℝ) * δ ≤ (r ^ n)⁻¹ := by
        calc
          1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
          _ = (r⁻¹) ^ n := by rw [hr_inv]
          _ = (r ^ n)⁻¹ := inv_pow r n
      have hrn_pos : 0 < r ^ n := pow_pos hr_mem.1 n
      have h1 : (n : ℝ) * δ * r ^ n ≤ 1 := by
        calc
          (n : ℝ) * δ * r ^ n ≤ (1 + (n : ℝ) * δ) * r ^ n := by nlinarith
          _ ≤ (r ^ n)⁻¹ * r ^ n := mul_le_mul_of_nonneg_right hpow hrn_pos.le
          _ = 1 := inv_mul_cancel₀ hrn_pos.ne'
      calc
        (n : ℝ) * r ^ n = ((n : ℝ) * δ * r ^ n) * δ⁻¹ := by
          field_simp [hδ_pos.ne']
        _ ≤ 1 * δ⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hδ_pos.le)
        _ = δ⁻¹ := one_mul _
    have hlim : Tendsto (fun n : ℕ ↦ (M * δ⁻¹) * r ^ n) atTop (𝓝 0) := by
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_mem.1.le hr_mem.2
      simpa only [mul_zero] using hpow0.const_mul (M * δ⁻¹)
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hlim
    · exact mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg _) (pow_nonneg hq_pos.le n))
    · have hr2 : r ^ 2 = q := Real.sq_sqrt hq_pos.le
      have hqr : q ^ n = r ^ n * r ^ n := by
        calc
          q ^ n = (r * r) ^ n := by rw [← sq, hr2]
          _ = r ^ n * r ^ n := mul_pow r r n
      rw [hqr]
      have hM_nn : 0 ≤ M := sq_nonneg _
      have hrn_nn : 0 ≤ r ^ n := pow_nonneg hr_mem.1.le n
      calc
        (n : ℝ) * (M * (r ^ n * r ^ n)) = M * ((n : ℝ) * r ^ n) * r ^ n := by ring
        _ ≤ M * δ⁻¹ * r ^ n := by gcongr; exact hnr_le n
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hC))
  refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  have hbound : (n : ℝ) * (M * q ^ n) < C := hn₀ n (le_trans (le_max_left _ _) hn)
  have hdiv : M * q ^ n ≤ C / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
  exact (hmid_decay n).trans hdiv

end ExponentialConvergence

section Targets

/-- **Dual extrapolation inequality (0-indexed)**: for sequences
`X, Xmid, Y, V, Vmid : ℕ → K` and a positive nonincreasing step-size sequence `γ : ℕ → ℝ`
with `Y 0 = (γ 0)⁻¹ • X 0`, `Xmid i = X i - γ i • V i`, `Y (i + 1) = Y i - Vmid i`, and
`X (i + 1) = γ (i + 1) • Y (i + 1)`, every `x : K` and `n : ℕ` satisfy
```
2 * ∑ i ∈ Finset.range n, ⟪Vmid i, Xmid i - x⟫_ℝ ≤
  ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
    ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2).
``` -/
theorem dual_extrapolation
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (X Xmid Y V Vmid : ℕ → K) (γ : ℕ → ℝ)
    (hγ_pos : ∀ i, 0 < γ i)
    (hγ_antitone : ∀ i, γ (i + 1) ≤ γ i)
    (hY₀ : Y 0 = (γ 0)⁻¹ • X 0)
    (hXmid : ∀ i, Xmid i = X i - γ i • V i)
    (hY_succ : ∀ i, Y (i + 1) = Y i - Vmid i)
    (hX_succ : ∀ i, X (i + 1) = γ (i + 1) • Y (i + 1))
    (x : K) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, ⟪Vmid i, Xmid i - x⟫_ℝ ≤
      ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
        ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) := by
  exact dual_extrapolation_aux X Xmid Y V Vmid γ hγ_pos hγ_antitone hY₀ hXmid hY_succ hX_succ x n

/-- A sequence that satisfies the extragradient recursion is `egSeq` from its first term. -/
private lemma eq_egSeq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {v : K → K} {γ : ℝ} {α : ℕ → K}
    (hα : ∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i))) : α = egSeq v γ (α 0) := by
  funext n
  induction n with
  | zero => rfl
  | succ k ih => rw [hα k, ih, egSeq_succ, egMidSeq_def]

/-- **Regret bound for the extragradient method.** If `v` is `L`-Lipschitz, `0 < γ` and
`γ * L ≤ 1`, the iterates `α (i + 1) = α i - γ • v (α i - γ • v (α i))` satisfy, for every `x`,
`∑_{i < n} ⟪v (α_{i+1/2}), α_{i+1/2} - x⟫ ≤ ‖x - α 0‖ ^ 2 / (2 * γ)`, where
`α_{i+1/2} = α i - γ • v (α i)`. -/
theorem ergodic_sum_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {v : K → K} {L γ : ℝ} (hγ : 0 < γ)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1)
    {α : ℕ → K} (hα : ∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i))) (x : K) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        ⟪v (α i - γ • v (α i)), (α i - γ • v (α i)) - x⟫_ℝ ≤ ‖x - α 0‖ ^ 2 / (2 * γ) := by
  have h := eq_egSeq hα
  have := ergodic_sum_le_egSeq hγ hv_lip hstep (α 0) x n
  simpa only [egMidSeq_def, ← h] using this

/-- **Ergodic rate for the extragradient method.** Let `v` be `L`-Lipschitz, `0 < γ`,
`γ * L ≤ 1`, and let `Φ : K → E` satisfy `c * ‖Φ x - Φ y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫` with `c > 0`.
If `α*` solves the variational inequality `∀ x, 0 ≤ ⟪v α*, x - α*⟫`, then the iterates satisfy
`‖(1 / n) ∑_{i < n} Φ (α_{i+1/2}) - Φ α*‖ ^ 2 ≤ ‖α* - α 0‖ ^ 2 / (2 * γ * c * n)` for `n > 0`, and
`∑ ‖Φ (α_{i+1/2}) - Φ α*‖ ^ 2` converges. -/
theorem ergodic_rate
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : K → K} {Φ : K → E} {L c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1)
    (hmono : ∀ x y : K, c * ‖Φ x - Φ y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)
    {α : ℕ → K} (hα : ∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i)))
    {αStar : K} (hvi : ∀ x : K, 0 ≤ ⟪v αStar, x - αStar⟫_ℝ) :
    (∀ n : ℕ, 0 < n →
      ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ (α i - γ • v (α i))) - Φ αStar‖ ^ 2 ≤
        ‖αStar - α 0‖ ^ 2 / (2 * γ * c * n)) ∧
    Summable (fun i : ℕ ↦ ‖Φ (α i - γ • v (α i)) - Φ αStar‖ ^ 2) := by
  have h := eq_egSeq hα
  have := ergodic_rate_egSeq (α₀ := α 0) hc hγ hv_lip hstep hmono hvi
  simpa only [egMidSeq_def, ← h] using this

/-- **Linear convergence of the extragradient method.** If `v` is `L`-Lipschitz and
`c`-strongly monotone with `c > 0` and a zero `α*`, and `0 < γ < 1 / L` (as `γ * L < 1`), there
the explicit rate `r = √(1 - min (γ c) ((1 - γ² L²) / 2))`, which depends only on `γ`, `L`, `c`,
lies in `(0, 1)` and every iterate sequence satisfies `‖α n - α*‖ ≤ r ^ n * ‖α 0 - α*‖`,
and the midpoints decay as `‖α_{n+1/2} - α*‖ ^ 2 = o(1 / n)`. -/
theorem linear_convergence
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {v : K → K} {L c γ : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hmono : ∀ x y : K, c * ‖x - y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)
    {αStar : K} (hzero : v αStar = 0) :
    Real.sqrt (1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2)) ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ α : ℕ → K,
      (∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i))) →
      (∀ n : ℕ, ‖α n - αStar‖ ≤
        (Real.sqrt (1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2))) ^ n * ‖α 0 - αStar‖) ∧
      (∀ C : ℝ, 0 < C → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ‖(α n - γ • v (α n)) - αStar‖ ^ 2 ≤ C / (n : ℝ)) := by
  obtain ⟨hr, h1, h2⟩ := linear_convergence_egSeq hc hL hγ hγL hv_lip hmono hzero
  refine ⟨hr, fun α hα ↦ ?_⟩
  have h := eq_egSeq hα
  refine ⟨fun n ↦ ?_, fun C hC ↦ ?_⟩
  · simpa only [← h] using h1 (α 0) n
  · simpa only [egMidSeq_def, ← h] using h2 (α 0) C hC

/-- **Sharpness at the boundary step `γ = 1 / L`.** For `v = id` on `ℝ`, which is `1`-Lipschitz
and `1`-strongly monotone with zero `0`, the extragradient iterates with `γ = 1` started at `1`
stay at `1`, although every midpoint is `0`: the last iterate does not converge. -/
theorem boundary_step_no_last_iterate :
    (∀ x y : ℝ, ‖(id x : ℝ) - id y‖ ≤ 1 * ‖x - y‖) ∧
    (∀ x y : ℝ, 1 * ‖x - y‖ ^ 2 ≤ ⟪(id x : ℝ) - id y, x - y⟫_ℝ) ∧
    ((id (0 : ℝ) : ℝ) = 0) ∧
    ∀ α : ℕ → ℝ, α 0 = 1 →
      (∀ i, α (i + 1) = α i - (1 : ℝ) • id (α i - (1 : ℝ) • id (α i))) →
      ∀ n : ℕ, α n = 1 ∧ α n - (1 : ℝ) • id (α n) = 0 := by
  have hseq : ∀ α : ℕ → ℝ, α 0 = 1 →
      (∀ i, α (i + 1) = α i - (1 : ℝ) • id (α i - (1 : ℝ) • id (α i))) → ∀ n, α n = 1 := by
    intro α h0 hα n
    induction n with
    | zero => exact h0
    | succ k ih => rw [hα k, ih]; norm_num
  refine ⟨fun x y ↦ by simp, fun x y ↦ ?_, rfl, fun α h0 hα n ↦ ?_⟩
  · simp only [id_eq, one_mul]
    exact (real_inner_self_eq_norm_sq (x - y)).ge
  · have := hseq α h0 hα n
    rw [this]
    norm_num

end Targets

end AnalysisBase.Monotone.Extragradient
