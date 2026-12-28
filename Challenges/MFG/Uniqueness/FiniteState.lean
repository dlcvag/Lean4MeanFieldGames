/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder
import MFG.Spec.Uniqueness.Basic
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: targets of `MFG.Uniqueness.FiniteState`

Public targets of `MFG.Uniqueness.FiniteState`, with statements copied verbatim from the
production theorems. Every definition used is in `Spec/`.
-/

open scoped BigOperators Topology
open Set Filter MFG.FiniteState

namespace MFG.Uniqueness

/-- Continuous-time Lasry–Lions uniqueness for finite-state MFGs: if `(u₁, m₁)` and `(u₂, m₂)`
solve the continuous-time finite-state MFG ODE system on `[0, T]` (`T ≥ 0`) with separated
Hamiltonian `H₀ t i p - F t m i`, Markov transition rate matrices `fun j i => Q t j p i`, convex
`H₀ t j`, strictly Lasry–Lions monotone running coupling `F t`, and Lasry–Lions monotone terminal
cost `uT`, then `m₁ t = m₂ t` and `u₁ t = u₂ t` for all `t ∈ [0, T]`.

Note: Replacing the zero-row-sum hypothesis `hRow` in the scratch statement of
`docs/FINITE_STATE_PLAN.md` §3.2 with `IsMarkovRateMatrix (fun j i => Q t j p i)` fixes a genuine
counterexample to `u₁ = u₂` at unpopulated states (recorded as Finding F1 in
`docs/proposals/FINITE-STATE-MFG.md`), while also eliminating `hStrictConvex`, `hCont`, and `hInt`.

Source: Gomes, Mohr, and Souza (2013), §2.10, Theorem 2, p. 114; finite-state counterpart of
Gomes, Pimentel, and Voskanyan (2016), §1.1.5, Theorem 1.3, printed p. 13. -/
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
  sorry

/-- Discrete-time Lasry–Lions uniqueness: under strict optimality of single-step transition
minimizers and Lasry–Lions monotonicity of `F k` (`k < N`) and `uN` on `ProbSimplex ι`, any two
horizon-`N` discrete-time MFG solutions `(u₁, m₁, P₁)` and `(u₂, m₂, P₂)` satisfy `m₁ k = m₂ k`
and `u₁ k = u₂ k` for all `k ≤ N`.

Source: Gomes, Mohr, and Souza (2010), §6.2, Theorem 6, p. 325, for separated costs. -/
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
  sorry

/-- Lasry–Lions uniqueness for the stationary discounted (`β > 0`) finite-state MFG system: under
Markov transition rate matrices `fun j i => Q j p i`, convexity of `H j`, and strict Lasry–Lions
monotonicity of `F` on `ProbSimplex ι`, any two solutions `(u₁, m₁)` and `(u₂, m₂)` satisfy
`m₁ = m₂` and `u₁ = u₂`.

Note: `IsMarkovRateMatrix (fun j i => Q j p i)` is genuinely required for `u₁ = u₂`; see Finding F1
in `docs/proposals/FINITE-STATE-MFG.md`.

Source: no printed source; Lasry–Lions cross-testing as in Gomes, Mohr, and Souza (2013), §2.10,
Theorem 2, p. 114, for a discounted variant of the system of §2.12, eq. (29), p. 117. -/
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
  sorry

/-- Cross-testing duality identity for two solutions `(u₁, m₁, Hbar₁)` and `(u₂, m₂, Hbar₂)` of the
stationary ergodic finite-state MFG system: the coupling monotonicity pairing plus the weighted
Bregman divergences of the Hamiltonians equals zero.

Source: Gomes, Mohr, and Souza (2013), §8, pp. 134–135; finite-state counterpart of Gomes,
Pimentel, and Voskanyan (2016), §1.1.5, eqs. (1.23)–(1.24), printed p. 13. -/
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
  sorry

/-- Stationary ergodic Lasry–Lions uniqueness: under convexity of the Hamiltonians
(`Q j p = -∇H_j(p)`) and strict Lasry–Lions monotonicity of `F` on `ProbSimplex ι`, any two
stationary ergodic solutions `(u₁, m₁, Hbar₁)` and `(u₂, m₂, Hbar₂)` have identical distribution
`m₁ = m₂` and effective Hamiltonian `Hbar₁ = Hbar₂`.

Source: Gomes, Mohr, and Souza (2013), §8, pp. 134–135; finite-state counterpart of Gomes,
Pimentel, and Voskanyan (2016), §1.1.4–1.1.5, printed pp. 12–13. -/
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
  sorry

end MFG.Uniqueness
