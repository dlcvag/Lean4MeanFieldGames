/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: Verification theorems for finite-state control

Targets from `MFG.FiniteState.Verification`: the verification theorems in continuous and discrete
time.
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
  sorry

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
  sorry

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
  sorry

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
  sorry

end MFG.FiniteState
