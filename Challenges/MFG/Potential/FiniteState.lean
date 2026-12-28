/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: Potential finite-state mean-field games

Targets from `MFG.Potential.FiniteState`: conservation of the total Hamiltonian and its derivative,
existence of a minimizer of the potential with its variational inequality, and the KKT form of that
inequality.
-/

open scoped BigOperators Topology

open Set Filter MFG.FiniteState

namespace MFG.Potential

/-- Existence of a potential minimizer and first-order variational inequality on `ProbSimplex ι`:
every continuous potential `Φ : (ι → ℝ) → ℝ` with directional derivative
`∑ i, F m i * (ν i - m i)` along simplex chords attains its minimum on `ProbSimplex ι` at some
`m_star ∈ ProbSimplex ι` satisfying `0 ≤ ∑ i, F m_star i * (ν i - m_star i)` for all
`ν ∈ ProbSimplex ι`.

Note: On the boundary `{m ∈ ProbSimplex ι | ∃ i, m i = 0}`, the unconstrained Euler–Lagrange
equality `F m_star i = λ` is replaced by the simplex variational inequality; see
`potential_vi_iff_kkt_on_support` for the equivalent support KKT conditions.

Source: Gomes (2011), §II, pp. 998–1000; Gomes, Mohr, and Souza (2013), §7, pp. 129–132. -/
theorem exists_potential_minimizer_and_vi {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    (hCont : ContinuousOn Φ (ProbSimplex ι))
    (hDiff : ∀ m ∈ ProbSimplex ι, ∀ ν ∈ ProbSimplex ι,
      HasDerivWithinAt (fun s : ℝ => Φ (m + s • (ν - m)))
        (∑ i, F m i * (ν i - m i)) (Icc 0 1) 0) :
    ∃ m_star ∈ ProbSimplex ι,
      IsMinOn Φ (ProbSimplex ι) m_star ∧
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i) := by
  sorry

/-- Karush–Kuhn–Tucker characterization of the simplex variational inequality: for
`m_star ∈ ProbSimplex ι`, `0 ≤ ∑ i, F m_star i * (ν i - m_star i)` holds for all
`ν ∈ ProbSimplex ι` if and only if `F m_star` equals the Lagrange multiplier
`∑ j, m_star j * F m_star j` on the support `{i | 0 < m_star i}` and is bounded below by
`∑ j, m_star j * F m_star j` on `{i | m_star i = 0}`.

Source: Gomes (2011), §II, p. 999; Gomes, Mohr, and Souza (2010), §3, pp. 315–316; Gomes, Mohr,
and Souza (2013), §7, p. 130. -/
theorem potential_vi_iff_kkt_on_support {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ι → ℝ} {m_star : ι → ℝ} (hm : m_star ∈ ProbSimplex ι) :
    (∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i)) ↔
      ((∀ i, 0 < m_star i → F m_star i = ∑ j, m_star j * F m_star j) ∧
        (∀ i, m_star i = 0 → ∑ j, m_star j * F m_star j ≤ F m_star i)) := by
  sorry

/-- Zero time derivative of the total Hamiltonian energy
`s ↦ (∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)` along any solution `(u, m)` of an
autonomous potential finite-state MFG system on `[0, T]`, where `Q i p` is the negative gradient
of `H₀ i` along `{q | q i = 0}` and `F (m t)` is the gradient of `Φ` along the constant-mass
affine subspace `{μ | ∑ i, μ i = ∑ i, m₀ i}`.

Note: Compared to the scratch statement in `docs/FINITE_STATE_PLAN.md` §3.2 (which assumed
pre-differentiated time-composition hypotheses `hChainH` and `hChainΦ`), this statement assumes the
structural gradient relations `Q_i(p) = -∇H_{0,i}(p)` and `F(m) = ∇Φ(m)` via `HasFDerivWithinAt`
and derives the time derivatives from both ODEs in `IsFiniteStateMFGSolution` via the chain rule.
Restricting the Fréchet derivatives to `{q | q i = 0}` and `{μ | ∑ i, μ i = ∑ i, m₀ i}` allows
Hamiltonians defined solely in off-diagonal difference coordinates as well as simplex potentials
such as Gibbs entropy `Φ(m) = ∑ i, m_i log m_i` with `F_i(m) = log m_i`.

Source: Gomes, Pimentel, and Voskanyan (2016), §6.7, Proposition 6.14 (finite-state counterpart),
printed p. 67; Gomes, Mohr, and Souza (2013), §7, Proposition 7, p. 131. -/
theorem hasDerivWithinAt_totalHamiltonian_zero {ι : Type*} [Fintype ι]
    {H₀ : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ}
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hSol : IsFiniteStateMFGSolution
      (fun _ i p μ => H₀ i p - F μ i) (fun _ i p _ => Q i p) m₀ uT T u m)
    (hRow : ∀ j p, ∑ i, Q j p i = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hGradH : ∀ i,
      HasFDerivWithinAt (H₀ i)
        (-∑ j : ι, Q i (stateDiff (u t) i) j •
          ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)
        {q : ι → ℝ | q i = 0} (stateDiff (u t) i))
    (hGradΦ :
      HasFDerivWithinAt Φ
        (∑ i : ι, F (m t) i • ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
        {μ : ι → ℝ | ∑ i, μ i = ∑ i, m₀ i} (m t)) :
    HasDerivWithinAt
      (fun s => (∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)) 0 (Icc 0 T) t := by
  sorry

/-- Conservation of the total Hamiltonian energy
`t ↦ (∑ i, m t i * H₀ i (stateDiff (u t) i)) - Φ (m t)` on `[0, T]` along solutions of an
autonomous potential finite-state MFG system.

Source: Gomes, Pimentel, and Voskanyan (2016), §6.7, Proposition 6.14 (finite-state counterpart),
printed p. 67; Gomes, Mohr, and Souza (2013), §7, Proposition 7, p. 131. -/
theorem totalHamiltonian_eq_initial {ι : Type*} [Fintype ι]
    {H₀ : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ}
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hSol : IsFiniteStateMFGSolution
      (fun _ i p μ => H₀ i p - F μ i) (fun _ i p _ => Q i p) m₀ uT T u m)
    (hRow : ∀ j p, ∑ i, Q j p i = 0)
    (hGradH : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      HasFDerivWithinAt (H₀ i)
        (-∑ j : ι, Q i (stateDiff (u s) i) j •
          ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)
        {q : ι → ℝ | q i = 0} (stateDiff (u s) i))
    (hGradΦ : ∀ s ∈ Icc (0 : ℝ) T,
      HasFDerivWithinAt Φ
        (∑ i : ι, F (m s) i • ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
        {μ : ι → ℝ | ∑ i, μ i = ∑ i, m₀ i} (m s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∑ i, m t i * H₀ i (stateDiff (u t) i)) - Φ (m t) =
      (∑ i, m₀ i * H₀ i (stateDiff (u 0) i)) - Φ m₀ := by
  sorry

end MFG.Potential
