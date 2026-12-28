/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.FiniteState.Kolmogorov

/-!
# Verification Theorems for Discrete- and Continuous-Time Finite-State Control

This module establishes Group 2 of the finite-state mean-field game library:

* `MFG.FiniteState.discrete_time_verification_le_cost`: discrete-time Bellman verification lower
  bound along any Markov kernel sequence.
* `MFG.FiniteState.discrete_time_verification_eq_cost`: discrete-time Bellman verification equality
  when each step attains equality in the dynamic programming equation.
* `MFG.FiniteState.verification_le_cost_of_hj_solution`: continuous-time Hamilton–Jacobi
  verification lower bound along any Kolmogorov trajectory driven by Markov rate matrices.
* `MFG.FiniteState.verification_eq_cost_of_optimal_feedback`: continuous-time Hamilton–Jacobi
  verification equality when the feedback transition rate matrix attains the Legendre–Fenchel
  equality.

## References

* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), §1.1.1, Theorem 1.1, printed p. 11.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  J. Math. Pures Appl. (9) **93**(2) (2010), §2, Proposition 1, pp. 311–312.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Continuous time finite state mean field games*,
  Appl. Math. Optim. **68**(1) (2013), §2, Proposition 1, pp. 104–105.
-/

open scoped BigOperators Topology
open Set Filter MeasureTheory

namespace MFG.FiniteState

/-- Discrete-time Bellman verification lower bound: if `m` starts with nonnegative components and
evolves forward under Markov kernels `α k`, and `u` satisfies the backward dynamic programming
inequality against `α k` at each step `k < N`, then the initial expected value
`∑ i, m 0 i * u 0 i` is bounded above by the running plus terminal expected cost.

Source: Gomes, Mohr, and Souza (2010), §2, Proposition 1, pp. 311–312. -/
theorem discrete_time_verification_le_cost {ι : Type*} [Fintype ι]
    {N : ℕ} {c : ℕ → ι → (ι → ℝ) → ℝ} {u m : ℕ → ι → ℝ} {α : ℕ → ι → ι → ℝ}
    (hα : ∀ k < N, IsMarkovKernel (α k))
    (hm₀_nonneg : ∀ i, 0 ≤ m 0 i)
    (hm_step : ∀ k < N, ∀ j, m (k + 1) j = ∑ i, m k i * α k i j)
    (hu_le : ∀ k < N, ∀ i, u k i ≤ c k i (α k i) + ∑ j, α k i j * u (k + 1) j) :
    ∑ i, m 0 i * u 0 i ≤
      (∑ k ∈ Finset.range N, ∑ i, m k i * c k i (α k i)) + ∑ i, m N i * u N i := by
  have hm_nonneg : ∀ k ≤ N, ∀ i, 0 ≤ m k i := by
    intro k
    induction k with
    | zero => exact fun _ => hm₀_nonneg
    | succ k ih =>
      intro hk i
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      rw [hm_step k hk_lt i]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (ih (Nat.le_of_lt hk_lt) j) ((hα k hk_lt j).1 i)
  have hprefix : ∀ K ≤ N, ∑ i, m 0 i * u 0 i ≤
      (∑ k ∈ Finset.range K, ∑ i, m k i * c k i (α k i)) + ∑ i, m K i * u K i := by
    intro K
    induction K with
    | zero =>
      intro _
      simp
    | succ K ih =>
      intro hK
      have hK_lt : K < N := Nat.lt_of_succ_le hK
      have hprev := ih (Nat.le_of_lt hK_lt)
      have hstep : ∑ i, m K i * u K i ≤
          (∑ i, m K i * c K i (α K i)) + ∑ j, m (K + 1) j * u (K + 1) j := by
        calc ∑ i, m K i * u K i
            ≤ ∑ i, m K i * (c K i (α K i) + ∑ j, α K i j * u (K + 1) j) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hu_le K hK_lt i) (hm_nonneg K (Nat.le_of_lt hK_lt) i)
          _ = (∑ i, m K i * c K i (α K i)) +
              ∑ i, m K i * ∑ j, α K i j * u (K + 1) j := by
              simp_rw [mul_add, Finset.sum_add_distrib]
          _ = (∑ i, m K i * c K i (α K i)) + ∑ j, m (K + 1) j * u (K + 1) j := by
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hm_step K hK_lt j, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (mul_assoc (m K i) (α K i j) (u (K + 1) j)).symm
      rw [Finset.sum_range_succ]
      linarith
  exact hprefix N le_rfl

/-- Discrete-time Bellman verification equality: if `m` evolves forward under `P` and `u` attains
equality in the backward dynamic programming equation at each step `k < N`, then
`∑ i, m 0 i * u 0 i` equals the total running plus terminal expected cost.

Source: Gomes, Mohr, and Souza (2010), §2, Proposition 1, pp. 311–312. -/
theorem discrete_time_verification_eq_cost {ι : Type*} [Fintype ι]
    {N : ℕ} {c : ℕ → ι → (ι → ℝ) → ℝ} {u m : ℕ → ι → ℝ} {P : ℕ → ι → ι → ℝ}
    (hm_step : ∀ k < N, ∀ j, m (k + 1) j = ∑ i, m k i * P k i j)
    (hu_eq : ∀ k < N, ∀ i, u k i = c k i (P k i) + ∑ j, P k i j * u (k + 1) j) :
    ∑ i, m 0 i * u 0 i =
      (∑ k ∈ Finset.range N, ∑ i, m k i * c k i (P k i)) + ∑ i, m N i * u N i := by
  have hprefix : ∀ K ≤ N, ∑ i, m 0 i * u 0 i =
      (∑ k ∈ Finset.range K, ∑ i, m k i * c k i (P k i)) + ∑ i, m K i * u K i := by
    intro K
    induction K with
    | zero =>
      intro _
      simp
    | succ K ih =>
      intro hK
      have hK_lt : K < N := Nat.lt_of_succ_le hK
      have hprev := ih (Nat.le_of_lt hK_lt)
      have hstep : ∑ i, m K i * u K i =
          (∑ i, m K i * c K i (P K i)) + ∑ j, m (K + 1) j * u (K + 1) j := by
        calc ∑ i, m K i * u K i
            = ∑ i, m K i * (c K i (P K i) + ∑ j, P K i j * u (K + 1) j) :=
              Finset.sum_congr rfl fun i _ => by rw [hu_eq K hK_lt i]
          _ = (∑ i, m K i * c K i (P K i)) +
              ∑ i, m K i * ∑ j, P K i j * u (K + 1) j := by
              simp_rw [mul_add, Finset.sum_add_distrib]
          _ = (∑ i, m K i * c K i (P K i)) + ∑ j, m (K + 1) j * u (K + 1) j := by
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hm_step K hK_lt j, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (mul_assoc (m K i) (P K i j) (u (K + 1) j)).symm
      rw [Finset.sum_range_succ]
      linarith
  exact hprefix N le_rfl

/-- Continuous-time verification lower bound for finite-state optimal control: if `u` solves the
backward Hamilton–Jacobi ODE `u'_i(t) = H_i(t, Δ_i u(t))` on `[0, T]` and `H_i` satisfies the
Legendre–Fenchel inequality `H_i(t, p) + L_i(t, α) + ∑ j, α_j p_j ≥ 0` along a Markov rate matrix
trajectory `α t`, then along the forward Kolmogorov trajectory `m` starting from `m₀ ≥ 0`, the
initial expected value `∑ i, m₀ i * u 0 i` is bounded above by the running plus terminal expected
cost.

Note: Compared to the scratch statement in `docs/FINITE_STATE_PLAN.md` §3.2, nonnegativity is
required only on the initial data `m₀` (since `kolmogorov_nonneg` propagates it to `[0, T]`), and
redundant continuity/pairing-integrability hypotheses are eliminated via
`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico`.

Source: Gomes, Pimentel, and Voskanyan (2016), §1.1.1, Theorem 1.1 (finite-state counterpart),
printed p. 11; Gomes, Mohr, and Souza (2013), §2, Proposition 1, pp. 104–105. -/
theorem verification_le_cost_of_hj_solution {ι : Type*} [Fintype ι]
    {H : ℝ → ι → (ι → ℝ) → ℝ} {L : ℝ → ι → (ι → ℝ) → ℝ}
    {α : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i)) (Icc 0 T) t)
    (hm : IsKolmogorovSolution α m₀ T m)
    (hα : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (α t))
    (hm₀_nonneg : ∀ i, 0 ≤ m₀ i)
    (hFenchel : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      0 ≤ H t i (stateDiff (u t) i) + L t i (α t i) + ∑ j, α t i j * stateDiff (u t) i j)
    (hCostInt : IntervalIntegrable
      (fun t => ∑ i, m t i * L t i (α t i)) MeasureTheory.volume 0 T) :
    ∑ i, m₀ i * u 0 i ≤
      (∫ t in (0 : ℝ)..T, ∑ i, m t i * L t i (α t i)) + ∑ i, m T i * u T i := by
  set g : ℝ → ℝ := fun t => -1 * ∑ i, m t i * u t i
  set g' : ℝ → ℝ := fun t =>
    -1 * ∑ i, m t i * (H t i (stateDiff (u t) i) + ∑ j, α t i j * stateDiff (u t) i j)
  set φ : ℝ → ℝ := fun t => ∑ i, m t i * L t i (α t i)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (g' t) (Icc 0 T) t := by
    intro t ht
    have hsum : HasDerivWithinAt (fun s => ∑ i, m s i * u s i)
        (∑ i, ((∑ j, m t j * α t j i) * u t i + m t i * H t i (stateDiff (u t) i)))
        (Icc 0 T) t :=
      HasDerivWithinAt.fun_sum fun i _ => (hm.2 t ht i).fun_mul (hu t ht i)
    have hgen : ∑ i, ((∑ j, m t j * α t j i) * u t i + m t i * H t i (stateDiff (u t) i)) =
        ∑ i, m t i * (H t i (stateDiff (u t) i) + ∑ j, α t i j * stateDiff (u t) i j) := by
      rw [Finset.sum_add_distrib, sum_mul_markovRateMatrix_eq_sum_stateDiff (hα t ht) (m t) (u t)]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, add_comm]
    rw [hgen] at hsum
    exact hsum.const_mul (-1)
  have hg_cont : ContinuousOn g (Icc 0 T) := fun t ht => (hg_deriv t ht).continuousWithinAt
  have hg_right : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt g (g' t) (Ioi t) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) T ∈ 𝓝[>] t :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩
    exact (hg_deriv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin hmem
  have hφ_int : IntegrableOn φ (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hCostInt
  have hle : ∀ t ∈ Ico (0 : ℝ) T, g' t ≤ φ t := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    have hm_nn := kolmogorov_nonneg hT hm₀_nonneg hm hα ht_Icc
    have hterm : ∀ i,
        -(m t i * (H t i (stateDiff (u t) i) + ∑ j, α t i j * stateDiff (u t) i j)) ≤
          m t i * L t i (α t i) := by
      intro i
      have hmul := mul_nonneg (hm_nn i) (hFenchel t ht_Icc i)
      linarith
    have hsum_le : ∑ i, -(m t i * (H t i (stateDiff (u t) i) +
        ∑ j, α t i j * stateDiff (u t) i j)) ≤ φ t :=
      Finset.sum_le_sum fun i _ => hterm i
    simpa [g', Finset.sum_neg_distrib] using hsum_le
  have hint_le := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    hT hg_cont hg_right hφ_int hle
  simp only [g, hm.1] at hint_le
  linarith

/-- Continuous-time verification equality for optimal feedback rates: when `α t` attains equality in
the Legendre–Fenchel relation `H_i(t, Δ_i u(t)) + L_i(t, α_i(t)) + ∑ j, α_{ij}(t) (Δ_i u(t))_j = 0`,
the initial expected value `∑ i, m₀ i * u 0 i` equals the running plus terminal expected cost.

Source: Gomes, Pimentel, and Voskanyan (2016), §1.1.1, Theorem 1.1 (finite-state counterpart),
printed p. 11; Gomes, Mohr, and Souza (2013), §2, Proposition 1, pp. 104–105. -/
theorem verification_eq_cost_of_optimal_feedback {ι : Type*} [Fintype ι]
    {H : ℝ → ι → (ι → ℝ) → ℝ} {L : ℝ → ι → (ι → ℝ) → ℝ}
    {α : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i)) (Icc 0 T) t)
    (hm : IsKolmogorovSolution α m₀ T m)
    (hα : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (α t))
    (hFenchel_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      H t i (stateDiff (u t) i) + L t i (α t i) + ∑ j, α t i j * stateDiff (u t) i j = 0)
    (hCostInt : IntervalIntegrable
      (fun t => ∑ i, m t i * L t i (α t i)) MeasureTheory.volume 0 T) :
    ∑ i, m₀ i * u 0 i =
      (∫ t in (0 : ℝ)..T, ∑ i, m t i * L t i (α t i)) + ∑ i, m T i * u T i := by
  set φ : ℝ → ℝ := fun t => ∑ i, m t i * L t i (α t i)
  set g₁ : ℝ → ℝ := fun t => -1 * ∑ i, m t i * u t i
  set g₂ : ℝ → ℝ := fun t => ∑ i, m t i * u t i
  have hg₂_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g₂ (-φ t) (Icc 0 T) t := by
    intro t ht
    have hsum : HasDerivWithinAt g₂
        (∑ i, ((∑ j, m t j * α t j i) * u t i + m t i * H t i (stateDiff (u t) i)))
        (Icc 0 T) t :=
      HasDerivWithinAt.fun_sum fun i _ => (hm.2 t ht i).fun_mul (hu t ht i)
    have hgen : ∑ i, ((∑ j, m t j * α t j i) * u t i + m t i * H t i (stateDiff (u t) i)) =
        -φ t := by
      rw [Finset.sum_add_distrib, sum_mul_markovRateMatrix_eq_sum_stateDiff (hα t ht) (m t) (u t)]
      simp_rw [← Finset.sum_add_distrib]
      have hterm : ∀ i, m t i * ∑ j, α t i j * stateDiff (u t) i j +
          m t i * H t i (stateDiff (u t) i) = -(m t i * L t i (α t i)) := by
        intro i
        have hmul := congrArg (m t i * ·) (hFenchel_eq t ht i)
        simp only [mul_add, mul_zero] at hmul
        linarith
      simp_rw [hterm, Finset.sum_neg_distrib]
      rfl
    rwa [hgen] at hsum
  have hg₁_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g₁ (φ t) (Icc 0 T) t := by
    intro t ht
    simpa only [g₁, mul_neg, neg_mul, one_mul, neg_neg] using (hg₂_deriv t ht).const_mul (-1)
  have hφ_int : IntegrableOn φ (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hCostInt
  have hle₁ := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    hT (fun t ht => (hg₁_deriv t ht).continuousWithinAt)
    (fun t ht => (hg₁_deriv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩))
    hφ_int (fun _ _ => le_rfl)
  have hle₂ := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    hT (fun t ht => (hg₂_deriv t ht).continuousWithinAt)
    (fun t ht => (hg₂_deriv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun s hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩))
    hφ_int.neg (fun _ _ => le_rfl)
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, g₁, g₂, hm.1] at hle₁ hle₂
  linarith

end MFG.FiniteState
