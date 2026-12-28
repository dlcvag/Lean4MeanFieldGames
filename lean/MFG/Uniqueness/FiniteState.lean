/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.FiniteState.Kolmogorov

/-!
# Lasry–Lions Duality and Uniqueness for Finite-State Mean-Field Games

This module establishes Group 3 of the finite-state mean-field game library:

* `MFG.Uniqueness.stationary_ergodic_duality_identity`: cross-testing duality identity for two
  solutions of the stationary ergodic finite-state MFG system.
* `MFG.Uniqueness.stationary_ergodic_unique_distribution_and_hbar`: uniqueness of `(m, Hbar)` for
  the stationary ergodic finite-state MFG system under convexity and strict Lasry–Lions
  monotonicity.
* `MFG.Uniqueness.stationary_discounted_unique_of_lasryLions`: uniqueness of `(m, u)` for the
  stationary discounted (`β > 0`) finite-state MFG system.
* `MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions`: uniqueness of `(m, u)` on `{0, …, N}`
  for the discrete-time finite-state MFG system.
* `MFG.Uniqueness.continuous_time_mfg_unique_of_lasryLions`: uniqueness of `(m, u)` on `[0, T]`
  for the continuous-time finite-state MFG ODE system.

## References

* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), §1.1.5, Theorem 1.3, printed p. 13.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  J. Math. Pures Appl. (9) **93**(2) (2010), §6.2, Theorem 6, p. 325.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Continuous time finite state mean field games*,
  Appl. Math. Optim. **68**(1) (2013), §2.10, Theorem 2, p. 114, and §2.13, Theorem 3(b),
  p. 118.
* R. Ferreira, D. A. Gomes, and M. Üçer, *Solving mean-field games with monotonicity methods in
  Banach spaces* (2025), revised manuscript, Problem 1.1, eq. (1.1), p. 2: the continuous-space
  discounted system. That paper proves existence only and leaves uniqueness aside (§1, p. 1).
-/

open scoped BigOperators Topology
open Set Filter MFG.FiniteState

namespace MFG.Uniqueness

private lemma stateDiff_sub_apply {ι : Type*} (u₁ u₂ : ι → ℝ) (j i : ι) :
    stateDiff (fun k => u₁ k - u₂ k) j i = stateDiff u₁ j i - stateDiff u₂ j i := by
  simp only [stateDiff]
  ring

/-- Cross-testing duality identity for two solutions `(u₁, m₁, Hbar₁)` and `(u₂, m₂, Hbar₂)` of the
stationary ergodic finite-state MFG system: the coupling monotonicity pairing plus the weighted
Bregman divergences of the Hamiltonians equals zero.

Source: the stationary analogue, not printed there, of the time-dependent identity in the proof
of Lemma 1 of Gomes, Mohr, and Souza (2013), §2.9, pp. 111–112, which leads to eq. (20), p. 112.
Continuous-space counterpart: Gomes, Pimentel, and Voskanyan (2016), §1.1.5, eqs. (1.23)–(1.24),
p. 13. -/
theorem stationary_ergodic_duality_identity {ι : Type*} [Fintype ι]
    {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {u₁ m₁ u₂ m₂ : ι → ℝ} {Hbar₁ Hbar₂ : ℝ}
    (hSol₁ : IsStationaryErgodicMFGSolution H Q F u₁ m₁ Hbar₁)
    (hSol₂ : IsStationaryErgodicMFGSolution H Q F u₂ m₂ Hbar₂)
    (hRow : ∀ j p, ∑ i, Q j p i = 0) :
    (∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i)) +
      (∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j) +
        ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i))) +
      (∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j) +
        ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i))) = 0 := by
  have hK₁ : ∑ j, m₁ j * ∑ i, Q j (stateDiff u₁ j) i *
      (stateDiff u₂ j i - stateDiff u₁ j i) = 0 := by
    have h := sum_mul_rowZero_eq_sum_stateDiff (fun j => hRow j (stateDiff u₁ j))
      m₁ (fun k => u₂ k - u₁ k)
    simp_rw [hSol₁.2.2, zero_mul, Finset.sum_const_zero, stateDiff_sub_apply] at h
    exact h.symm
  have hK₂ : ∑ j, m₂ j * ∑ i, Q j (stateDiff u₂ j) i *
      (stateDiff u₁ j i - stateDiff u₂ j i) = 0 := by
    have h := sum_mul_rowZero_eq_sum_stateDiff (fun j => hRow j (stateDiff u₂ j))
      m₂ (fun k => u₁ k - u₂ k)
    simp_rw [hSol₂.2.2, zero_mul, Finset.sum_const_zero, stateDiff_sub_apply] at h
    exact h.symm
  have hHJB : ∑ j, (H j (stateDiff u₁ j) - H j (stateDiff u₂ j)) * (m₁ j - m₂ j) =
      ∑ j, (F m₁ j - F m₂ j) * (m₁ j - m₂ j) := by
    have hdiff : ∀ j, H j (stateDiff u₁ j) - H j (stateDiff u₂ j) =
        (F m₁ j - F m₂ j) + (Hbar₁ - Hbar₂) := fun j => by
      rw [hSol₁.2.1 j, hSol₂.2.1 j]; ring
    simp_rw [hdiff, add_mul]
    rw [Finset.sum_add_distrib]
    have hconst : ∑ j, (Hbar₁ - Hbar₂) * (m₁ j - m₂ j) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hSol₁.1.2, hSol₂.1.2, sub_self, mul_zero]
    rw [hconst, add_zero]
  have hsplit₁ : ∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j) +
      ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i)) =
      (∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j))) +
        ∑ j, m₁ j * ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hsplit₂ : ∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j) +
      ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i)) =
      (∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j))) +
        ∑ j, m₂ j * ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have halg : (∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j))) +
      (∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j))) =
      -∑ j, (H j (stateDiff u₁ j) - H j (stateDiff u₂ j)) * (m₁ j - m₂ j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit₁, hsplit₂, hK₁, hK₂, add_zero, add_zero]
  linarith

/-- Stationary ergodic Lasry–Lions uniqueness: under convexity of the Hamiltonians
(`Q j p = -∇H_j(p)`) and strict Lasry–Lions monotonicity of `F` on `ProbSimplex ι`, any two
stationary ergodic solutions `(u₁, m₁, Hbar₁)` and `(u₂, m₂, Hbar₂)` have identical distribution
`m₁ = m₂` and effective Hamiltonian `Hbar₁ = Hbar₂`.

Source: Gomes, Mohr, and Souza (2013), §2.13, Theorem 3(b), p. 118, which assumes Assumptions 2,
3 and contractivity and argues through the trend to equilibrium; the direct cross-testing proof
here follows the continuous-space argument of Gomes, Pimentel, and Voskanyan (2016), §1.1.4–1.1.5,
pp. 12–13. -/
theorem stationary_ergodic_unique_distribution_and_hbar {ι : Type*} [Fintype ι]
    {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {u₁ m₁ u₂ m₂ : ι → ℝ} {Hbar₁ Hbar₂ : ℝ}
    (hSol₁ : IsStationaryErgodicMFGSolution H Q F u₁ m₁ Hbar₁)
    (hSol₂ : IsStationaryErgodicMFGSolution H Q F u₂ m₂ Hbar₂)
    (hRow : ∀ j p, ∑ i, Q j p i = 0)
    (hConvex : ∀ j p₁ p₂,
      H j p₂ - H j p₁ + ∑ i, Q j p₁ i * (p₂ i - p₁ i) ≥ 0)
    (hMono : IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) F) :
    m₁ = m₂ ∧ Hbar₁ = Hbar₂ := by
  have hdual := stationary_ergodic_duality_identity hSol₁ hSol₂ hRow
  have hB₁ : 0 ≤ ∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j) +
      ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i)) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hSol₁.1.1 j) (hConvex j (stateDiff u₁ j) (stateDiff u₂ j))
  have hB₂ : 0 ≤ ∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j) +
      ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i)) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hSol₂.1.1 j) (hConvex j (stateDiff u₂ j) (stateDiff u₁ j))
  have hF_nonpos : ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i) ≤ 0 := by linarith
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    linarith [hMono hSol₁.1 hSol₂.1 hne]
  refine ⟨hm_eq, ?_⟩
  have hHdiff : ∀ j, H j (stateDiff u₁ j) - H j (stateDiff u₂ j) = Hbar₁ - Hbar₂ := fun j => by
    have h₁ := hSol₁.2.1 j
    have h₂ := hSol₂.2.1 j
    rw [← hm_eq] at h₂
    linarith
  have hbar_ge : 0 ≤ Hbar₁ - Hbar₂ := by
    have hsum_eq : ∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j)) = Hbar₁ - Hbar₂ := by
      simp_rw [hHdiff, ← Finset.sum_mul, hSol₂.1.2, one_mul]
    have hK₂ : ∑ j, m₂ j * ∑ i, Q j (stateDiff u₂ j) i *
        (stateDiff u₁ j i - stateDiff u₂ j i) = 0 := by
      have h := sum_mul_rowZero_eq_sum_stateDiff (fun j => hRow j (stateDiff u₂ j))
        m₂ (fun k => u₁ k - u₂ k)
      simp_rw [hSol₂.2.2, zero_mul, Finset.sum_const_zero, stateDiff_sub_apply] at h
      exact h.symm
    have hsplit : ∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j) +
        ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i)) =
        (Hbar₁ - Hbar₂) + 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, hsum_eq, hK₂]
    linarith [hB₂]
  have hbar_le : 0 ≤ Hbar₂ - Hbar₁ := by
    have hsum_eq : ∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j)) = Hbar₂ - Hbar₁ := by
      have hneg : ∀ j, H j (stateDiff u₂ j) - H j (stateDiff u₁ j) = Hbar₂ - Hbar₁ :=
        fun j => by linarith [hHdiff j]
      simp_rw [hneg, ← Finset.sum_mul, hSol₁.1.2, one_mul]
    have hK₁ : ∑ j, m₁ j * ∑ i, Q j (stateDiff u₁ j) i *
        (stateDiff u₂ j i - stateDiff u₁ j i) = 0 := by
      have h := sum_mul_rowZero_eq_sum_stateDiff (fun j => hRow j (stateDiff u₁ j))
        m₁ (fun k => u₂ k - u₁ k)
      simp_rw [hSol₁.2.2, zero_mul, Finset.sum_const_zero, stateDiff_sub_apply] at h
      exact h.symm
    have hsplit : ∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j) +
        ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i)) =
        (Hbar₂ - Hbar₁) + 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, hsum_eq, hK₁]
    linarith [hB₁]
  linarith

private lemma hamDiff_nonneg_at_max {ι : Type*} [Fintype ι]
    {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ}
    (hMarkov : ∀ p, IsMarkovRateMatrix (fun j i => Q j p i))
    (hConvex : ∀ j p₁ p₂, 0 ≤ H j p₂ - H j p₁ + ∑ i, Q j p₁ i * (p₂ i - p₁ i))
    {u₁ u₂ : ι → ℝ} {i₀ : ι}
    (hmax : ∀ k, u₁ k - u₂ k ≤ u₁ i₀ - u₂ i₀) :
    0 ≤ H i₀ (stateDiff u₁ i₀) - H i₀ (stateDiff u₂ i₀) := by
  have hB := hConvex i₀ (stateDiff u₂ i₀) (stateDiff u₁ i₀)
  have hQ_nonpos : ∑ k, Q i₀ (stateDiff u₂ i₀) k *
      (stateDiff u₁ i₀ k - stateDiff u₂ i₀ k) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ => ?_
    by_cases hk : i₀ = k
    · subst hk
      simp [stateDiff]
    · have hQ_nn : 0 ≤ Q i₀ (stateDiff u₂ i₀) k :=
        (hMarkov (stateDiff u₂ i₀)).1 i₀ k hk
      have hdiff_np : stateDiff u₁ i₀ k - stateDiff u₂ i₀ k ≤ 0 := by
        simp only [stateDiff]
        linarith [hmax k]
      exact mul_nonpos_of_nonneg_of_nonpos hQ_nn hdiff_np
  linarith

/-- Lasry–Lions uniqueness for the stationary discounted (`β > 0`) finite-state MFG system: under
Markov transition rate matrices `fun j i => Q j p i`, convexity of `H j`, and strict Lasry–Lions
monotonicity of `F` on `ProbSimplex ι`, any two solutions `(u₁, m₁)` and `(u₂, m₂)` satisfy
`m₁ = m₂` and `u₁ = u₂`.

Note: `IsMarkovRateMatrix (fun j i => Q j p i)` is genuinely required for `u₁ = u₂`; see Finding F1
in `docs/proposals/FINITE-STATE-MFG.md`.

Source: no printed source. The argument is the Lasry–Lions cross-testing of Gomes, Mohr, and
Souza (2013), §2.10, Theorem 2, p. 114, applied to a discounted variant of the stationary system
of §2.12, Definition 3, eq. (29), p. 117; that paper has no discounted system. Continuous-space
counterpart of the system: Ferreira, Gomes, and Üçer (2025, revised manuscript), Problem 1.1,
eq. (1.1), p. 2, which does not treat uniqueness. -/
theorem stationary_discounted_unique_of_lasryLions {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 < β)
    {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ}
    {F : (ι → ℝ) → ι → ℝ} {m₀ : ι → ℝ}
    {u₁ m₁ u₂ m₂ : ι → ℝ}
    (hSol₁ : IsStationaryDiscountedMFGSolution β H Q F m₀ u₁ m₁)
    (hSol₂ : IsStationaryDiscountedMFGSolution β H Q F m₀ u₂ m₂)
    (hMarkov : ∀ p, IsMarkovRateMatrix (fun j i => Q j p i))
    (hConvex : ∀ j p₁ p₂,
      0 ≤ H j p₂ - H j p₁ + ∑ i, Q j p₁ i * (p₂ i - p₁ i))
    (hMono : IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) F) :
    m₁ = m₂ ∧ u₁ = u₂ := by
  have hK : β * ∑ i, (m₁ i - m₂ i) * (u₁ i - u₂ i) =
      (∑ j, m₁ j * ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₁ j i - stateDiff u₂ j i)) -
        (∑ j, m₂ j * ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i)) := by
    have hm_diff : ∀ i, β * (m₁ i - m₂ i) =
        (∑ j, m₁ j * Q j (stateDiff u₁ j) i) - ∑ j, m₂ j * Q j (stateDiff u₂ j) i := fun i => by
      have h₁ := hSol₁.2.2 i
      have h₂ := hSol₂.2.2 i
      linarith
    calc β * ∑ i, (m₁ i - m₂ i) * (u₁ i - u₂ i)
        = ∑ i, (β * (m₁ i - m₂ i)) * (u₁ i - u₂ i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (mul_assoc β _ _).symm
      _ = (∑ i, (∑ j, m₁ j * Q j (stateDiff u₁ j) i) * (u₁ i - u₂ i)) -
            ∑ i, (∑ j, m₂ j * Q j (stateDiff u₂ j) i) * (u₁ i - u₂ i) := by
          simp_rw [hm_diff, sub_mul, Finset.sum_sub_distrib]
      _ = _ := by
          rw [sum_mul_rowZero_eq_sum_stateDiff (fun j => (hMarkov (stateDiff u₁ j)).2 j) m₁
              (fun k => u₁ k - u₂ k),
            sum_mul_rowZero_eq_sum_stateDiff (fun j => (hMarkov (stateDiff u₂ j)).2 j) m₂
              (fun k => u₁ k - u₂ k)]
          simp_rw [stateDiff_sub_apply]
  have hHJB : β * ∑ i, (m₁ i - m₂ i) * (u₁ i - u₂ i) +
      ∑ i, (H i (stateDiff u₁ i) - H i (stateDiff u₂ i)) * (m₁ i - m₂ i) =
      ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i) := by
    have hu_diff : ∀ i, β * (u₁ i - u₂ i) + (H i (stateDiff u₁ i) - H i (stateDiff u₂ i)) =
        F m₁ i - F m₂ i := fun i => by
      linarith [hSol₁.2.1 i, hSol₂.2.1 i]
    calc β * ∑ i, (m₁ i - m₂ i) * (u₁ i - u₂ i) +
          ∑ i, (H i (stateDiff u₁ i) - H i (stateDiff u₂ i)) * (m₁ i - m₂ i)
        = ∑ i, (β * (u₁ i - u₂ i) + (H i (stateDiff u₁ i) - H i (stateDiff u₂ i))) *
            (m₁ i - m₂ i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i) := by simp_rw [hu_diff]
  have hB₁_eq : ∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j) +
      ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i)) =
      (∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j))) -
        ∑ j, m₁ j * ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₁ j i - stateDiff u₂ j i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      have hneg : ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i) =
          -∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₁ j i - stateDiff u₂ j i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hneg]
      ring
  have hB₂_eq : ∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j) +
      ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i)) =
      (∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j))) +
        ∑ j, m₂ j * ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have halg : (∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j))) +
      (∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j))) =
      -∑ j, (H j (stateDiff u₁ j) - H j (stateDiff u₂ j)) * (m₁ j - m₂ j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB₁_nn : 0 ≤ ∑ j, m₁ j * (H j (stateDiff u₂ j) - H j (stateDiff u₁ j) +
      ∑ i, Q j (stateDiff u₁ j) i * (stateDiff u₂ j i - stateDiff u₁ j i)) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hSol₁.1.1 j) (hConvex j (stateDiff u₁ j) (stateDiff u₂ j))
  have hB₂_nn : 0 ≤ ∑ j, m₂ j * (H j (stateDiff u₁ j) - H j (stateDiff u₂ j) +
      ∑ i, Q j (stateDiff u₂ j) i * (stateDiff u₁ j i - stateDiff u₂ j i)) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hSol₂.1.1 j) (hConvex j (stateDiff u₂ j) (stateDiff u₁ j))
  have hF_nonpos : ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i) ≤ 0 := by
    linarith [hK, hHJB, hB₁_eq, hB₂_eq, halg, hB₁_nn, hB₂_nn]
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    linarith [hMono hSol₁.1 hSol₂.1 hne]
  refine ⟨hm_eq, ?_⟩
  have hne_ι : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    have hsum := hSol₁.1.2
    simp at hsum
  have hcmp : ∀ v₁ v₂ : ι → ℝ,
      (∀ i, β * v₁ i + H i (stateDiff v₁ i) = β * v₂ i + H i (stateDiff v₂ i)) →
      ∀ i, v₁ i ≤ v₂ i := by
    intro v₁ v₂ heq i
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun k => v₁ k - v₂ k) Finset.univ_nonempty
    have hmax : ∀ k, v₁ k - v₂ k ≤ v₁ i₀ - v₂ i₀ := fun k => hi₀ k (Finset.mem_univ k)
    have hH_nn := hamDiff_nonneg_at_max hMarkov hConvex hmax
    have hβ_np : β * (v₁ i₀ - v₂ i₀) ≤ 0 := by linarith [heq i₀]
    have hi₀_np : v₁ i₀ - v₂ i₀ ≤ 0 := nonpos_of_mul_nonpos_right hβ_np hβ
    linarith [hmax i]
  have heq_rhs : ∀ i, β * u₁ i + H i (stateDiff u₁ i) = β * u₂ i + H i (stateDiff u₂ i) := by
    intro i
    rw [hSol₁.2.1 i, hSol₂.2.1 i, hm_eq]
  funext i
  exact le_antisymm (hcmp u₁ u₂ heq_rhs i) (hcmp u₂ u₁ (fun k => (heq_rhs k).symm) i)

/-- Discrete-time Lasry–Lions uniqueness: under strict optimality of single-step transition
minimizers and Lasry–Lions monotonicity of `F k` (`k < N`) and `uN` on `ProbSimplex ι`, any two
horizon-`N` discrete-time MFG solutions `(u₁, m₁, P₁)` and `(u₂, m₂, P₂)` satisfy `m₁ k = m₂ k`
and `u₁ k = u₂ k` for all `k ≤ N`.

Source: Gomes, Mohr, and Souza (2010), §6.2, Theorem 6, p. 325, under Assumptions 4, 7 and 8
(§2, pp. 311–312); the separated cost `c₀ k i p + F k m i` is the structure of eq. (8), p. 312. -/
theorem discrete_time_mfg_unique_of_lasryLions {ι : Type*} [Fintype ι]
    {N : ℕ} {c₀ : ℕ → ι → (ι → ℝ) → ℝ} {F : ℕ → (ι → ℝ) → ι → ℝ}
    {m₀ : ι → ℝ} {uN : (ι → ℝ) → ι → ℝ}
    {u₁ m₁ u₂ m₂ : ℕ → ι → ℝ} {P₁ P₂ : ℕ → ι → ι → ℝ}
    (hSol₁ : IsDiscreteTimeMFGSolution N (fun k i p m => c₀ k i p + F k m i) m₀ uN u₁ m₁ P₁)
    (hSol₂ : IsDiscreteTimeMFGSolution N (fun k i p m => c₀ k i p + F k m i) m₀ uN u₂ m₂ P₂)
    (hm₀ : m₀ ∈ ProbSimplex ι)
    (hStrictMin : ∀ k < N, ∀ i, ∀ p₁ ∈ ProbSimplex ι, ∀ p₂ ∈ ProbSimplex ι, ∀ w : ι → ℝ,
      p₁ ≠ p₂ →
      (∀ q ∈ ProbSimplex ι, c₀ k i p₁ + ∑ j, p₁ j * w j ≤ c₀ k i q + ∑ j, q j * w j) →
      c₀ k i p₁ + ∑ j, p₁ j * w j < c₀ k i p₂ + ∑ j, p₂ j * w j)
    (hMonoF : ∀ k < N, IsLasryLionsMonotoneOn (ProbSimplex ι) (F k))
    (hMonoN : IsLasryLionsMonotoneOn (ProbSimplex ι) uN) :
    (∀ k ≤ N, m₁ k = m₂ k) ∧ (∀ k ≤ N, u₁ k = u₂ k) := by
  have hm₁_mem : ∀ k ≤ N, m₁ k ∈ ProbSimplex ι := by
    intro k
    induction k with
    | zero => intro _; simpa [hSol₁.1] using hm₀
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have heq : m₁ (k + 1) = fun j => ∑ i, m₁ k i * P₁ k i j := funext (hSol₁.2.2.2.2 k hk_lt)
      rw [heq]
      exact markovKernel_pushforward_mem_probSimplex (hSol₁.2.2.1 k hk_lt)
        (ih (Nat.le_of_lt hk_lt))
  have hm₂_mem : ∀ k ≤ N, m₂ k ∈ ProbSimplex ι := by
    intro k
    induction k with
    | zero => intro _; simpa [hSol₂.1] using hm₀
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have heq : m₂ (k + 1) = fun j => ∑ i, m₂ k i * P₂ k i j := funext (hSol₂.2.2.2.2 k hk_lt)
      rw [heq]
      exact markovKernel_pushforward_mem_probSimplex (hSol₂.2.2.1 k hk_lt)
        (ih (Nat.le_of_lt hk_lt))
  set G₁ : ℕ → ι → ℝ := fun k i =>
    (c₀ k i (P₂ k i) + ∑ j, P₂ k i j * u₁ (k + 1) j) -
      (c₀ k i (P₁ k i) + ∑ j, P₁ k i j * u₁ (k + 1) j)
  set G₂ : ℕ → ι → ℝ := fun k i =>
    (c₀ k i (P₁ k i) + ∑ j, P₁ k i j * u₂ (k + 1) j) -
      (c₀ k i (P₂ k i) + ∑ j, P₂ k i j * u₂ (k + 1) j)
  have hmin₁ : ∀ k < N, ∀ i, ∀ q ∈ ProbSimplex ι,
      c₀ k i (P₁ k i) + ∑ j, P₁ k i j * u₁ (k + 1) j ≤
        c₀ k i q + ∑ j, q j * u₁ (k + 1) j := by
    intro k hk i q hq
    have ⟨heq, hle⟩ := hSol₁.2.2.2.1 k hk i
    linarith [hle q hq]
  have hmin₂ : ∀ k < N, ∀ i, ∀ q ∈ ProbSimplex ι,
      c₀ k i (P₂ k i) + ∑ j, P₂ k i j * u₂ (k + 1) j ≤
        c₀ k i q + ∑ j, q j * u₂ (k + 1) j := by
    intro k hk i q hq
    have ⟨heq, hle⟩ := hSol₂.2.2.2.1 k hk i
    linarith [hle q hq]
  have hG₁_nn : ∀ k < N, ∀ i, 0 ≤ G₁ k i := fun k hk i => by
    simp only [G₁, sub_nonneg]
    exact hmin₁ k hk i (P₂ k i) (hSol₂.2.2.1 k hk i)
  have hG₂_nn : ∀ k < N, ∀ i, 0 ≤ G₂ k i := fun k hk i => by
    simp only [G₂, sub_nonneg]
    exact hmin₂ k hk i (P₁ k i) (hSol₁.2.2.1 k hk i)
  set D : ℕ → ℝ := fun k => ∑ i, (m₁ k i - m₂ k i) * (u₁ k i - u₂ k i)
  have hstep : ∀ k < N, D k - D (k + 1) =
      (∑ i, (F k (m₁ k) i - F k (m₂ k) i) * (m₁ k i - m₂ k i)) +
        ∑ i, (m₁ k i * G₂ k i + m₂ k i * G₁ k i) := by
    intro k hk
    have hu₁_eq : ∀ i, u₁ k i = c₀ k i (P₁ k i) + F k (m₁ k) i +
        ∑ j, P₁ k i j * u₁ (k + 1) j := fun i => (hSol₁.2.2.2.1 k hk i).1
    have hu₂_eq : ∀ i, u₂ k i = c₀ k i (P₂ k i) + F k (m₂ k) i +
        ∑ j, P₂ k i j * u₂ (k + 1) j := fun i => (hSol₂.2.2.2.1 k hk i).1
    have hD_next : D (k + 1) = ∑ i, (m₁ k i * ∑ j, P₁ k i j * (u₁ (k + 1) j - u₂ (k + 1) j) -
        m₂ k i * ∑ j, P₂ k i j * (u₁ (k + 1) j - u₂ (k + 1) j)) := by
      simp only [D]
      have hm_diff : ∀ j, m₁ (k + 1) j - m₂ (k + 1) j =
          ∑ i, (m₁ k i * P₁ k i j - m₂ k i * P₂ k i j) := fun j => by
        rw [hSol₁.2.2.2.2 k hk j, hSol₂.2.2.2.2 k hk j, ← Finset.sum_sub_distrib]
      simp_rw [hm_diff, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hD_next]
    simp only [D, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G₁, G₂, hu₁_eq i, hu₂_eq i, mul_sub, Finset.sum_sub_distrib]
    ring
  have htele : ∀ K ≤ N, D 0 - D K =
      ∑ k ∈ Finset.range K, ((∑ i, (F k (m₁ k) i - F k (m₂ k) i) * (m₁ k i - m₂ k i)) +
        ∑ i, (m₁ k i * G₂ k i + m₂ k i * G₁ k i)) := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have hK_lt : K < N := Nat.lt_of_succ_le hK
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hK_lt), ← hstep K hK_lt]
      ring
  have hD₀ : D 0 = 0 := by simp [D, hSol₁.1, hSol₂.1]
  have hDN_nn : 0 ≤ D N := by
    have hN : D N = ∑ i, (uN (m₁ N) i - uN (m₂ N) i) * (m₁ N i - m₂ N i) := by
      simp only [D, hSol₁.2.1, hSol₂.2.1]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hN]
    exact hMonoN (hm₁_mem N le_rfl) (hm₂_mem N le_rfl)
  have hsum_zero : ∑ k ∈ Finset.range N,
      ((∑ i, (F k (m₁ k) i - F k (m₂ k) i) * (m₁ k i - m₂ k i)) +
        ∑ i, (m₁ k i * G₂ k i + m₂ k i * G₁ k i)) = 0 := by
    have hnonpos : ∑ k ∈ Finset.range N,
        ((∑ i, (F k (m₁ k) i - F k (m₂ k) i) * (m₁ k i - m₂ k i)) +
          ∑ i, (m₁ k i * G₂ k i + m₂ k i * G₁ k i)) ≤ 0 := by
      linarith [htele N le_rfl, hD₀, hDN_nn]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range N,
        ((∑ i, (F k (m₁ k) i - F k (m₂ k) i) * (m₁ k i - m₂ k i)) +
          ∑ i, (m₁ k i * G₂ k i + m₂ k i * G₁ k i)) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hk_lt : k < N := Finset.mem_range.mp hk
      refine add_nonneg (hMonoF k hk_lt (hm₁_mem k hk_lt.le) (hm₂_mem k hk_lt.le)) ?_
      exact Finset.sum_nonneg fun i _ =>
        add_nonneg (mul_nonneg ((hm₁_mem k hk_lt.le).1 i) (hG₂_nn k hk_lt i))
          (mul_nonneg ((hm₂_mem k hk_lt.le).1 i) (hG₁_nn k hk_lt i))
    exact le_antisymm hnonpos hnonneg
  have hterm_zero : ∀ k < N, ∀ i, m₁ k i * G₂ k i = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k hk => by
      have hk_lt : k < N := Finset.mem_range.mp hk
      exact add_nonneg (hMonoF k hk_lt (hm₁_mem k hk_lt.le) (hm₂_mem k hk_lt.le))
        (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg ((hm₁_mem k hk_lt.le).1 i) (hG₂_nn k hk_lt i))
            (mul_nonneg ((hm₂_mem k hk_lt.le).1 i) (hG₁_nn k hk_lt i)))).mp hsum_zero
    intro k hk i
    have hk_eq := hall k (Finset.mem_range.mpr hk)
    have hF_nn := hMonoF k hk (hm₁_mem k hk.le) (hm₂_mem k hk.le)
    have hGsum_nn : 0 ≤ ∑ j, (m₁ k j * G₂ k j + m₂ k j * G₁ k j) :=
      Finset.sum_nonneg fun j _ =>
        add_nonneg (mul_nonneg ((hm₁_mem k hk.le).1 j) (hG₂_nn k hk j))
          (mul_nonneg ((hm₂_mem k hk.le).1 j) (hG₁_nn k hk j))
    have hGsum_zero : ∑ j, (m₁ k j * G₂ k j + m₂ k j * G₁ k j) = 0 := by linarith
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      add_nonneg (mul_nonneg ((hm₁_mem k hk.le).1 j) (hG₂_nn k hk j))
        (mul_nonneg ((hm₂_mem k hk.le).1 j) (hG₁_nn k hk j))).mp hGsum_zero i (Finset.mem_univ i)
    have h1 := mul_nonneg ((hm₁_mem k hk.le).1 i) (hG₂_nn k hk i)
    have h2 := mul_nonneg ((hm₂_mem k hk.le).1 i) (hG₁_nn k hk i)
    linarith
  have hm_eq : ∀ k ≤ N, m₁ k = m₂ k := by
    intro k
    induction k with
    | zero => intro _; rw [hSol₁.1, hSol₂.1]
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have hprev : m₁ k = m₂ k := ih (Nat.le_of_lt hk_lt)
      funext j
      rw [hSol₁.2.2.2.2 k hk_lt j, hSol₂.2.2.2.2 k hk_lt j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hprev]
      rcases eq_or_lt_of_le ((hm₁_mem k hk_lt.le).1 i) with hm0 | hm_pos
      · rw [← hm0, zero_mul, zero_mul]
      · have hG₂_zero : G₂ k i = 0 :=
          (mul_eq_zero.mp (hterm_zero k hk_lt i)).resolve_left hm_pos.ne'
        have hP_eq : P₂ k i = P₁ k i := by
          by_contra hne
          have hlt := hStrictMin k hk_lt i (P₂ k i) (hSol₂.2.2.1 k hk_lt i)
            (P₁ k i) (hSol₁.2.2.1 k hk_lt i) (u₂ (k + 1)) hne (hmin₂ k hk_lt i)
          simp only [G₂] at hG₂_zero
          linarith
        rw [hP_eq]
  refine ⟨hm_eq, ?_⟩
  have hu_back : ∀ r ≤ N, u₁ (N - r) = u₂ (N - r) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [hSol₁.2.1, hSol₂.2.1, hm_eq N le_rfl]
    | succ r ih =>
      intro hr
      set k := N - (r + 1)
      have hk_lt : k < N := Nat.sub_lt_of_pos_le (Nat.succ_pos r) hr
      have hsucc : k + 1 = N - r := by omega
      have hu_next : u₁ (k + 1) = u₂ (k + 1) := hsucc ▸ ih (Nat.le_of_succ_le hr)
      have hm_k : m₁ k = m₂ k := hm_eq k hk_lt.le
      funext i
      have ⟨heq₁, hle₁⟩ := hSol₁.2.2.2.1 k hk_lt i
      have ⟨heq₂, hle₂⟩ := hSol₂.2.2.2.1 k hk_lt i
      have h12 : u₁ k i ≤ u₂ k i := by
        have h := hle₁ (P₂ k i) (hSol₂.2.2.1 k hk_lt i)
        rw [hm_k, hu_next] at h
        linarith [heq₂]
      have h21 : u₂ k i ≤ u₁ k i := by
        have h := hle₂ (P₁ k i) (hSol₁.2.2.1 k hk_lt i)
        rw [← hm_k, ← hu_next] at h
        linarith [heq₁]
      exact le_antisymm h12 h21
  intro k hk
  have hk_eq : k = N - (N - k) := by omega
  rw [hk_eq]
  exact hu_back (N - k) (Nat.sub_le N k)

private lemma finiteState_hj_comparison {ι : Type*} [Fintype ι]
    {H₀ : ℝ → ι → (ι → ℝ) → ℝ} {Q : ℝ → ι → (ι → ℝ) → ι → ℝ}
    {V : ℝ → ι → ℝ} {T : ℝ} {u₁ u₂ : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hu₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun s => u₁ s i) (H₀ t i (stateDiff (u₁ t) i) - V t i) (Icc 0 T) t)
    (hu₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun s => u₂ s i) (H₀ t i (stateDiff (u₂ t) i) - V t i) (Icc 0 T) t)
    (hMarkov : ∀ t ∈ Icc (0 : ℝ) T, ∀ p, IsMarkovRateMatrix (fun j i => Q t j p i))
    (hConvex : ∀ t ∈ Icc (0 : ℝ) T, ∀ j p₁ p₂,
      0 ≤ H₀ t j p₂ - H₀ t j p₁ + ∑ i, Q t j p₁ i * (p₂ i - p₁ i))
    (hT_le : ∀ i, u₁ T i ≤ u₂ T i) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i, u₁ t i ≤ u₂ t i := by
  intro t₁ ht₁ i₁
  have : Nonempty ι := ⟨i₁⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have ht0 : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
    subst ht0
    exact hT_le i₁
  by_contra hgt
  have hpos : 0 < u₁ t₁ i₁ - u₂ t₁ i₁ := sub_pos.mpr (lt_of_not_ge hgt)
  set δ : ℝ := (u₁ t₁ i₁ - u₂ t₁ i₁) / (2 * T)
  have hδ_pos : 0 < δ := div_pos hpos (mul_pos two_pos hT_pos)
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  set M : ℝ → ℝ := fun s =>
    Finset.univ.sup' hne (fun i => u₁ s i - u₂ s i) - δ * (T - s)
  have hdiff_cont : ∀ i ∈ (Finset.univ : Finset ι),
      ContinuousOn (fun s => u₁ s i - u₂ s i) (Icc 0 T) := fun i _ s hs =>
    ((hu₁ s hs i).fun_sub (hu₂ s hs i)).continuousWithinAt
  have hM_cont : ContinuousOn M (Icc 0 T) :=
    (ContinuousOn.finset_sup'_apply hne hdiff_cont).sub
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT_pos.le⟩ hM_cont
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i => u₁ t₀ i - u₂ t₀ i)
  have hMt₁ : 0 < M t₁ := by
    have hsup_ge : u₁ t₁ i₁ - u₂ t₁ i₁ ≤ Finset.univ.sup' hne (fun i => u₁ t₁ i - u₂ t₁ i) :=
      Finset.le_sup' (fun i => u₁ t₁ i - u₂ t₁ i) (Finset.mem_univ i₁)
    have hbar_le : δ * (T - t₁) ≤ δ * T :=
      mul_le_mul_of_nonneg_left (by linarith [ht₁.1]) hδ_pos.le
    have hδT : δ * T = (u₁ t₁ i₁ - u₂ t₁ i₁) / 2 := by
      simp only [δ]
      field_simp [hT_pos.ne']
    simp only [M]
    linarith
  have hMt₀_pos : 0 < M t₀ := lt_of_lt_of_le hMt₁ (ht₀_max ht₁)
  have hMT_np : M T ≤ 0 := by
    simp only [M, sub_self, mul_zero, sub_zero, Finset.sup'_le_iff]
    intro i _
    linarith [hT_le i]
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀.2 fun heq => by linarith [heq ▸ hMt₀_pos, hMT_np]
  set φ : ℝ → ℝ := fun s => u₁ s i₀ - u₂ s i₀ - δ * (T - s)
  have hφ_le_M : ∀ s, φ s ≤ M s := fun s =>
    sub_le_sub_right (Finset.le_sup' (fun i => u₁ s i - u₂ s i) (Finset.mem_univ i₀)) _
  have hφ_t₀ : φ t₀ = M t₀ := by simp only [φ, M, hi₀_eq]
  have hφ_deriv : HasDerivWithinAt φ
      (H₀ t₀ i₀ (stateDiff (u₁ t₀) i₀) - H₀ t₀ i₀ (stateDiff (u₂ t₀) i₀) + δ)
      (Ioi t₀) t₀ := by
    have hmem : Icc (0 : ℝ) T ∈ 𝓝[>] t₀ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀_lt) fun s hs => ⟨ht₀.1.trans hs.1.le, hs.2.le⟩
    have hu_d := ((hu₁ t₀ ht₀ i₀).fun_sub (hu₂ t₀ ht₀ i₀)).mono_of_mem_nhdsWithin hmem
    have hbar_d : HasDerivWithinAt (fun s => δ * (T - s)) (-δ) (Ioi t₀) t₀ := by
      simpa only [id_eq, zero_sub, mul_neg, mul_one] using
        ((hasDerivWithinAt_const t₀ (Ioi t₀) T).fun_sub
          (hasDerivWithinAt_id t₀ (Ioi t₀))).const_mul δ
    have hcomb := hu_d.fun_sub hbar_d
    convert hcomb using 1
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope] at hφ_deriv
  have hdiff_set : Ioi t₀ \ {t₀} = Ioi t₀ := sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)
  rw [hdiff_set] at hφ_deriv
  have hslope_np : ∀ᶠ s in 𝓝[>] t₀, slope φ t₀ s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
    have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨ht₀.1.trans hs.1.le, hs.2.le⟩
    have hφ_le : φ s ≤ φ t₀ := (hφ_le_M s).trans ((ht₀_max hs_Icc).trans_eq hφ_t₀.symm)
    simp only [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ_le) (sub_pos.mpr hs.1).le
  have hd_np : H₀ t₀ i₀ (stateDiff (u₁ t₀) i₀) - H₀ t₀ i₀ (stateDiff (u₂ t₀) i₀) + δ ≤ 0 :=
    le_of_tendsto hφ_deriv hslope_np
  have hmax_i₀ : ∀ k, u₁ t₀ k - u₂ t₀ k ≤ u₁ t₀ i₀ - u₂ t₀ i₀ := fun k =>
    hi₀_eq ▸ Finset.le_sup' (fun i => u₁ t₀ i - u₂ t₀ i) (Finset.mem_univ k)
  have hH_nn := hamDiff_nonneg_at_max (hMarkov t₀ ht₀) (hConvex t₀ ht₀) hmax_i₀
  linarith

/-- Continuous-time Lasry–Lions uniqueness for finite-state MFGs: if `(u₁, m₁)` and `(u₂, m₂)`
solve the continuous-time finite-state MFG ODE system on `[0, T]` (`T ≥ 0`) with separated
Hamiltonian `H₀ t i p - F t m i`, Markov transition rate matrices `fun j i => Q t j p i`, convex
`H₀ t j`, strictly Lasry–Lions monotone running coupling `F t`, and Lasry–Lions monotone terminal
cost `uT`, then `m₁ t = m₂ t` and `u₁ t = u₂ t` for all `t ∈ [0, T]`.

Note: Replacing the zero-row-sum hypothesis `hRow` in the scratch statement of
`docs/FINITE_STATE_PLAN.md` §3.2 with `IsMarkovRateMatrix (fun j i => Q t j p i)` fixes a genuine
counterexample to `u₁ = u₂` at unpopulated states (recorded as Finding F1 in
`docs/proposals/FINITE-STATE-MFG.md`), while also eliminating `hStrictConvex`, `hCont`, and `hInt`.

Source: Gomes, Mohr, and Souza (2013), §2.10, Theorem 2, p. 114, under the monotonicity
Assumptions 1–3 of §2.8, pp. 109–110. Continuous-space counterpart: Gomes, Pimentel, and
Voskanyan (2016), §1.1.5, Theorem 1.3, p. 13. -/
theorem continuous_time_mfg_unique_of_lasryLions {ι : Type*} [Fintype ι]
    {H₀ : ℝ → ι → (ι → ℝ) → ℝ} {Q : ℝ → ι → (ι → ℝ) → ι → ℝ}
    {F : ℝ → (ι → ℝ) → ι → ℝ} {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ}
    {u₁ m₁ u₂ m₂ : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hSol₁ : IsFiniteStateMFGSolution
      (fun t i p m => H₀ t i p - F t m i) (fun t i p _ => Q t i p) m₀ uT T u₁ m₁)
    (hSol₂ : IsFiniteStateMFGSolution
      (fun t i p m => H₀ t i p - F t m i) (fun t i p _ => Q t i p) m₀ uT T u₂ m₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) T, m₁ t ∈ ProbSimplex ι)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) T, m₂ t ∈ ProbSimplex ι)
    (hMarkov : ∀ t ∈ Icc (0 : ℝ) T, ∀ p, IsMarkovRateMatrix (fun j i => Q t j p i))
    (hConvex : ∀ t ∈ Icc (0 : ℝ) T, ∀ j p₁ p₂,
      0 ≤ H₀ t j p₂ - H₀ t j p₁ + ∑ i, Q t j p₁ i * (p₂ i - p₁ i))
    (hMonoF : ∀ t ∈ Icc (0 : ℝ) T, IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) (F t))
    (hMonoT : IsLasryLionsMonotoneOn (ProbSimplex ι) uT) :
    (∀ t ∈ Icc (0 : ℝ) T, m₁ t = m₂ t) ∧ (∀ t ∈ Icc (0 : ℝ) T, u₁ t = u₂ t) := by
  have hm_eq : ∀ t ∈ Icc (0 : ℝ) T, m₁ t = m₂ t := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hSol₁.1, hSol₂.1]
    set g : ℝ → ℝ := fun t => ∑ i, (u₁ t i - u₂ t i) * (m₁ t i - m₂ t i)
    set B₁ : ℝ → ℝ := fun t => ∑ j, m₁ t j * (H₀ t j (stateDiff (u₂ t) j) -
      H₀ t j (stateDiff (u₁ t) j) +
      ∑ i, Q t j (stateDiff (u₁ t) j) i * (stateDiff (u₂ t) j i - stateDiff (u₁ t) j i))
    set B₂ : ℝ → ℝ := fun t => ∑ j, m₂ t j * (H₀ t j (stateDiff (u₁ t) j) -
      H₀ t j (stateDiff (u₂ t) j) +
      ∑ i, Q t j (stateDiff (u₂ t) j) i * (stateDiff (u₁ t) j i - stateDiff (u₂ t) j i))
    set CF : ℝ → ℝ := fun t => ∑ i, (F t (m₁ t) i - F t (m₂ t) i) * (m₁ t i - m₂ t i)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt g (-(CF t + B₁ t + B₂ t)) (Icc 0 T) t := by
      intro t ht
      have hterm : ∀ i, HasDerivWithinAt
          (fun s => (u₁ s i - u₂ s i) * (m₁ s i - m₂ s i))
          (((H₀ t i (stateDiff (u₁ t) i) - F t (m₁ t) i) -
              (H₀ t i (stateDiff (u₂ t) i) - F t (m₂ t) i)) * (m₁ t i - m₂ t i) +
            (u₁ t i - u₂ t i) * ((∑ j, m₁ t j * Q t j (stateDiff (u₁ t) j) i) -
              ∑ j, m₂ t j * Q t j (stateDiff (u₂ t) j) i)) (Icc 0 T) t := fun i =>
        ((hSol₁.2.2.1 t ht i).fun_sub (hSol₂.2.2.1 t ht i)).fun_mul
          ((hSol₁.2.2.2 t ht i).fun_sub (hSol₂.2.2.2 t ht i))
      have hsum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
      convert hsum using 2
      have hQ₁ := sum_mul_rowZero_eq_sum_stateDiff
        (fun j => (hMarkov t ht (stateDiff (u₁ t) j)).2 j) (m₁ t) (fun k => u₁ t k - u₂ t k)
      have hQ₂ := sum_mul_rowZero_eq_sum_stateDiff
        (fun j => (hMarkov t ht (stateDiff (u₂ t) j)).2 j) (m₂ t) (fun k => u₁ t k - u₂ t k)
      simp_rw [stateDiff_sub_apply] at hQ₁ hQ₂
      have hK_part : ∑ i, (u₁ t i - u₂ t i) *
          ((∑ j, m₁ t j * Q t j (stateDiff (u₁ t) j) i) -
            ∑ j, m₂ t j * Q t j (stateDiff (u₂ t) j) i) =
          (∑ j, m₁ t j * ∑ i, Q t j (stateDiff (u₁ t) j) i *
            (stateDiff (u₁ t) j i - stateDiff (u₂ t) j i)) -
          (∑ j, m₂ t j * ∑ i, Q t j (stateDiff (u₂ t) j) i *
            (stateDiff (u₁ t) j i - stateDiff (u₂ t) j i)) := by
        calc ∑ i, (u₁ t i - u₂ t i) *
              ((∑ j, m₁ t j * Q t j (stateDiff (u₁ t) j) i) -
                ∑ j, m₂ t j * Q t j (stateDiff (u₂ t) j) i)
            = (∑ i, (∑ j, m₁ t j * Q t j (stateDiff (u₁ t) j) i) * (u₁ t i - u₂ t i)) -
                ∑ i, (∑ j, m₂ t j * Q t j (stateDiff (u₂ t) j) i) * (u₁ t i - u₂ t i) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [hQ₁, hQ₂]
      rw [Finset.sum_add_distrib, hK_part]
      simp only [CF, B₁, B₂]
      have hB₁_expand : ∑ j, m₁ t j * (H₀ t j (stateDiff (u₂ t) j) -
          H₀ t j (stateDiff (u₁ t) j) +
          ∑ i, Q t j (stateDiff (u₁ t) j) i * (stateDiff (u₂ t) j i - stateDiff (u₁ t) j i)) =
          (∑ j, m₁ t j * (H₀ t j (stateDiff (u₂ t) j) - H₀ t j (stateDiff (u₁ t) j))) -
          (∑ j, m₁ t j * ∑ i, Q t j (stateDiff (u₁ t) j) i *
            (stateDiff (u₁ t) j i - stateDiff (u₂ t) j i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          have hneg : ∑ i, Q t j (stateDiff (u₁ t) j) i *
              (stateDiff (u₂ t) j i - stateDiff (u₁ t) j i) =
              -∑ i, Q t j (stateDiff (u₁ t) j) i *
                (stateDiff (u₁ t) j i - stateDiff (u₂ t) j i) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hneg]
          ring
      have hB₂_expand : ∑ j, m₂ t j * (H₀ t j (stateDiff (u₁ t) j) -
          H₀ t j (stateDiff (u₂ t) j) +
          ∑ i, Q t j (stateDiff (u₂ t) j) i * (stateDiff (u₁ t) j i - stateDiff (u₂ t) j i)) =
          (∑ j, m₂ t j * (H₀ t j (stateDiff (u₁ t) j) - H₀ t j (stateDiff (u₂ t) j))) +
          (∑ j, m₂ t j * ∑ i, Q t j (stateDiff (u₂ t) j) i *
            (stateDiff (u₁ t) j i - stateDiff (u₂ t) j i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      have hHF : ∑ i, ((H₀ t i (stateDiff (u₁ t) i) - F t (m₁ t) i) -
            (H₀ t i (stateDiff (u₂ t) i) - F t (m₂ t) i)) * (m₁ t i - m₂ t i) =
          -(∑ j, m₁ t j * (H₀ t j (stateDiff (u₂ t) j) - H₀ t j (stateDiff (u₁ t) j))) -
            (∑ j, m₂ t j * (H₀ t j (stateDiff (u₁ t) j) - H₀ t j (stateDiff (u₂ t) j))) -
            ∑ i, (F t (m₁ t) i - F t (m₂ t) i) * (m₁ t i - m₂ t i) := by
        simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hB₁_expand, hB₂_expand, hHF]
      ring
    have hB₁_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B₁ t := fun t ht =>
      Finset.sum_nonneg fun j _ =>
        mul_nonneg ((hm₁ t ht).1 j) (hConvex t ht j (stateDiff (u₁ t) j) (stateDiff (u₂ t) j))
    have hB₂_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B₂ t := fun t ht =>
      Finset.sum_nonneg fun j _ =>
        mul_nonneg ((hm₂ t ht).1 j) (hConvex t ht j (stateDiff (u₂ t) j) (stateDiff (u₁ t) j))
    have hCF_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ CF t := fun t ht => by
      by_cases hne : m₁ t = m₂ t
      · simp [CF, hne]
      · exact (hMonoF t ht (hm₁ t ht) (hm₂ t ht) hne).le
    have hg'_np : ∀ t ∈ Icc (0 : ℝ) T, -(CF t + B₁ t + B₂ t) ≤ 0 := fun t ht => by
      linarith [hCF_nn t ht, hB₁_nn t ht, hB₂_nn t ht]
    have hg_cont : ContinuousOn g (Icc 0 T) := fun t ht => (hg_deriv t ht).continuousWithinAt
    have hg_anti : AntitoneOn g (Icc 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont
        (fun t ht => (hg_deriv t (interior_subset ht)).mono interior_subset)
        (fun t ht => hg'_np t (interior_subset ht))
    have hg0 : g 0 = 0 := by simp [g, hSol₁.1, hSol₂.1]
    have hT_mem : T ∈ Icc (0 : ℝ) T := ⟨hT_pos.le, le_rfl⟩
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT_pos.le⟩
    have hgT_nn : 0 ≤ g T := by
      simp only [g, hSol₁.2.1, hSol₂.2.1]
      exact hMonoT (hm₁ T hT_mem) (hm₂ T hT_mem)
    have hg_eq_zero : ∀ s ∈ Icc (0 : ℝ) T, g s = 0 := fun s hs =>
      le_antisymm ((hg_anti h0_mem hs hs.1).trans_eq hg0) (hgT_nn.trans (hg_anti hs hT_mem hs.2))
    intro t ht
    have hg_zero_deriv : HasDerivWithinAt g 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr hg_eq_zero (hg_eq_zero t ht)
    have hderiv_eq : -(CF t + B₁ t + B₂ t) = 0 :=
      UniqueDiffWithinAt.eq_deriv (Icc 0 T) (uniqueDiffOn_Icc hT_pos t ht)
        (hg_deriv t ht) hg_zero_deriv
    have hCF_np : CF t ≤ 0 := by linarith [hB₁_nn t ht, hB₂_nn t ht]
    by_contra hne
    linarith [hMonoF t ht (hm₁ t ht) (hm₂ t ht) hne]
  refine ⟨hm_eq, ?_⟩
  intro t ht
  have hu₁_v : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun r => u₁ r i)
        (H₀ s i (stateDiff (u₁ s) i) - F s (m₁ s) i) (Icc 0 T) s := hSol₁.2.2.1
  have hu₂_v : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (fun r => u₂ r i)
        (H₀ s i (stateDiff (u₂ s) i) - F s (m₁ s) i) (Icc 0 T) s := fun s hs i => by
    rw [hm_eq s hs]
    exact hSol₂.2.2.1 s hs i
  have hT_eq : ∀ i, u₁ T i = u₂ T i := fun i => by
    rw [hSol₁.2.1, hSol₂.2.1, hm_eq T ⟨hT, le_rfl⟩]
  funext i
  exact le_antisymm
    (finiteState_hj_comparison hT hu₁_v hu₂_v hMarkov hConvex (fun k => (hT_eq k).le) t ht i)
    (finiteState_hj_comparison hT hu₂_v hu₁_v hMarkov hConvex (fun k => (hT_eq k).ge) t ht i)

end MFG.Uniqueness
