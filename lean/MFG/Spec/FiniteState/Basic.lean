/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: finite-state mean-field games

Definitions only. This file is part of the trusted specification layer. It collects the core
definitions for discrete-time, continuous-time, and stationary mean-field games on a finite state
space `ι`:

* `MFG.FiniteState.ProbSimplex`: the probability simplex in `ι → ℝ`.
* `MFG.FiniteState.stateDiff`: the state-difference vector `(Δ_i u)_j = u j - u i`.
* `MFG.FiniteState.IsMarkovRateMatrix` and `MFG.FiniteState.IsMarkovKernel`: continuous-time Markov
  transition rate matrices (infinitesimal generators) and discrete-time row-stochastic Markov
  kernels.
* `MFG.FiniteState.IsKolmogorovSolution`: trajectories solving the forward Kolmogorov ODE on
  `[0, T]` for given rate data (not required to be a Markov generator).
* `MFG.FiniteState.IsFiniteStateMFGSolution`: coupled forward-backward ODE system on `[0, T]`.
* `MFG.FiniteState.IsStationaryErgodicMFGSolution` and
  `MFG.FiniteState.IsStationaryDiscountedMFGSolution`: stationary ergodic and discounted systems
  (the discounted one has no printed finite-state source; see its docstring).
* `MFG.FiniteState.IsDiscreteTimeMFGSolution`: horizon-`N` discrete-time MFG system.
* `MFG.FiniteState.IsLasryLionsMonotoneOn` and `MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn`:
  finite-state Lasry–Lions monotonicity conditions.

## References

* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), Preface (bibliographical notes) pp. 4–5 and §1.1,
  pp. 10–13: the continuous-space counterparts of these definitions.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  J. Math. Pures Appl. (9) **93**(2) (2010), 308–328.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Continuous time finite state mean field games*,
  Appl. Math. Optim. **68**(1) (2013), 99–143.
* R. Ferreira, D. A. Gomes, and M. Üçer, *Solving mean-field games with monotonicity methods in
  Banach spaces* (2025), revised manuscript.
-/

open scoped BigOperators
open Set

namespace MFG.FiniteState

/-- The probability simplex on a finite state space `ι`, represented directly in `ι → ℝ` as
`{m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1}` (avoiding Mathlib's deprecated `stdSimplex` API while
keeping distributions in the concrete normed space `ι → ℝ`).

Source: Gomes, Mohr, and Souza (2010), §1, p. 309 (the simplex `S`); Gomes, Mohr, and Souza
(2013), §2, p. 102 (the simplex `S^d`). -/
def ProbSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1 }

/-- The state-indexed finite difference vector `(Δ_i u)_j = u j - u i` playing the role of the
spatial gradient `Du(x)` in finite-state Hamilton–Jacobi equations.

Source: Gomes, Mohr, and Souza (2013), §2.4, p. 104 (the difference operator `Δ_i`, unnumbered).
Continuous-space counterpart: `Dx u` in Gomes, Pimentel, and Voskanyan (2016), §1.1.1,
eq. (1.9), p. 10. -/
def stateDiff {ι : Type*} (u : ι → ℝ) (i : ι) : ι → ℝ :=
  fun j => u j - u i

/-- A matrix `Q : ι → ι → ℝ` is a continuous-time Markov transition rate matrix (infinitesimal
generator) if all off-diagonal entries are nonnegative and every row sums to zero.

Source: Gomes, Mohr, and Souza (2013), §2.1, p. 103 (the transition rate matrix `β`). -/
def IsMarkovRateMatrix {ι : Type*} [Fintype ι] (Q : ι → ι → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

/-- A matrix `P : ι → ι → ℝ` is a discrete-time row-stochastic Markov transition kernel if each
row `P i` belongs to `ProbSimplex ι`.

Source: Gomes, Mohr, and Souza (2010), §1, p. 309 (the stochastic matrices `S^d`). -/
def IsMarkovKernel {ι : Type*} [Fintype ι] (P : ι → ι → ℝ) : Prop :=
  ∀ i, P i ∈ ProbSimplex ι

/-- A trajectory `m : ℝ → ι → ℝ` solves the forward Kolmogorov (Markov master) ODE on `[0, T]`
with rate data `Q : ℝ → ι → ι → ℝ` (not required to be a Markov generator) and initial
datum `m₀` (not required to lie in `ProbSimplex ι`).

Differentiation is stated non-vacuously via `HasDerivWithinAt` on `Icc 0 T`.

Source: Gomes, Mohr, and Souza (2013), §2.1, eq. (1), p. 103, where `β` is a transition rate
matrix. Continuous-space counterpart: the transport equation (1.17), §1.1.2, p. 11, of Gomes,
Pimentel, and Voskanyan (2016). -/
def IsKolmogorovSolution {ι : Type*} [Fintype ι]
    (Q : ℝ → ι → ι → ℝ) (m₀ : ι → ℝ) (T : ℝ) (m : ℝ → ι → ℝ) : Prop :=
  m 0 = m₀ ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    HasDerivWithinAt (fun s => m s i) (∑ j, m t j * Q t j i) (Icc 0 T) t)

/-- A pair `(u, m)` of trajectories `ℝ → ι → ℝ` solves the continuous-time finite-state
mean-field game ODE system on `[0, T]` with Hamiltonians
`H : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ℝ`, rate data `Q : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ` (not
required to be a Markov generator, nor tied to `H`), initial datum `m₀`, and terminal cost
`uT : (ι → ℝ) → ι → ℝ`. The predicate does not require `m t ∈ ProbSimplex ι`; theorems add the
hypotheses they need.

Note: Writing `-u'_i(t) + H_i(t, Δ_i u(t), m(t)) = 0` from the literature as
`HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i) (m t)) (Icc 0 T) t` is algebraically
identical and avoids double negation.

Source: Gomes, Mohr, and Souza (2013), §2.6, eqs. (12)–(13), p. 108, which write
`-du^i/dt = h(Δ_i u, θ, i)` (so `H = -h`) and take the rates `α*` of eqs. (5)–(6), §2.4,
pp. 104–105. Continuous-space counterpart: Gomes, Pimentel, and Voskanyan (2016), §1.1.3,
eq. (1.18), p. 12. -/
def IsFiniteStateMFGSolution {ι : Type*} [Fintype ι]
    (H : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ℝ)
    (Q : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (m₀ : ι → ℝ) (uT : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (u m : ℝ → ι → ℝ) : Prop :=
  m 0 = m₀ ∧
  u T = uT (m T) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i) (m t)) (Icc 0 T) t) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
    HasDerivWithinAt (fun s => m s i)
      (∑ j, m t j * Q t j (stateDiff (u t) j) (m t) i) (Icc 0 T) t)

/-- A triple `(u, m, Hbar)` solves the stationary ergodic finite-state mean-field game system with
reduced Hamiltonians `H : ι → (ι → ℝ) → ℝ`, rate data `Q : ι → (ι → ℝ) → ι → ℝ` (not required
to be a Markov generator, nor tied to `H`), and mean-field coupling `F : (ι → ℝ) → ι → ℝ`.

Source: Gomes, Mohr, and Souza (2013), §2.12, Definition 3, eq. (29), p. 117, with the coupling
separated as in §2.8, p. 110. Continuous-space counterpart: Gomes, Pimentel, and Voskanyan
(2016), §1.1.4, eq. (1.21), p. 12. -/
def IsStationaryErgodicMFGSolution {ι : Type*} [Fintype ι]
    (H : ι → (ι → ℝ) → ℝ) (Q : ι → (ι → ℝ) → ι → ℝ)
    (F : (ι → ℝ) → ι → ℝ)
    (u m : ι → ℝ) (Hbar : ℝ) : Prop :=
  m ∈ ProbSimplex ι ∧
  (∀ i, H i (stateDiff u i) = F m i + Hbar) ∧
  (∀ i, ∑ j, m j * Q j (stateDiff u j) i = 0)

/-- A pair `(u, m)` solves the stationary discounted finite-state mean-field game system with
discount `β` (no sign condition is imposed here), reduced Hamiltonians `H : ι → (ι → ℝ) → ℝ`,
rate data `Q : ι → (ι → ℝ) → ι → ℝ` (not required to be a Markov generator, nor tied to `H`),
coupling `F : (ι → ℝ) → ι → ℝ`, and inflow/reference distribution `m₀`.

Source: no printed source. This is a project variant, with a discount, of the ergodic system of
Gomes, Mohr, and Souza (2013), §2.12, Definition 3, eq. (29), p. 117; that paper has no
discounted system. Continuous-space counterpart: Ferreira, Gomes, and Üçer (2025, revised
manuscript), Problem 1.1, eq. (1.1), p. 2 (discount `1`, inflow density `1`). -/
def IsStationaryDiscountedMFGSolution {ι : Type*} [Fintype ι]
    (β : ℝ) (H : ι → (ι → ℝ) → ℝ) (Q : ι → (ι → ℝ) → ι → ℝ)
    (F : (ι → ℝ) → ι → ℝ) (m₀ : ι → ℝ)
    (u m : ι → ℝ) : Prop :=
  m ∈ ProbSimplex ι ∧
  (∀ i, β * u i + H i (stateDiff u i) = F m i) ∧
  (∀ i, β * (m i - m₀ i) = ∑ j, m j * Q j (stateDiff u j) i)

/-- A triple `(u, m, P)` on horizon `N : ℕ` solves the discrete-time finite-state mean-field game
system with single-step transition cost `c : ℕ → ι → (ι → ℝ) → (ι → ℝ) → ℝ`, initial distribution
`m₀`, and terminal cost `uN`.

Here `c k i p m` is the expected one-step cost `∑_j c_ij(π, p) p_j` of row `p`, which depends only
on the agent's own row, as in Assumption 7, §2, p. 312 of the source.

Source: Gomes, Mohr, and Souza (2010), §1, Definitions 1–2 and eq. (1), pp. 309–310. -/
def IsDiscreteTimeMFGSolution {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ℕ → ι → (ι → ℝ) → (ι → ℝ) → ℝ)
    (m₀ : ι → ℝ) (uN : (ι → ℝ) → ι → ℝ)
    (u m : ℕ → ι → ℝ) (P : ℕ → ι → ι → ℝ) : Prop :=
  m 0 = m₀ ∧
  u N = uN (m N) ∧
  (∀ k < N, IsMarkovKernel (P k)) ∧
  (∀ k < N, ∀ i,
    u k i = c k i (P k i) (m k) + ∑ j, P k i j * u (k + 1) j ∧
    ∀ p ∈ ProbSimplex ι,
      u k i ≤ c k i p (m k) + ∑ j, p j * u (k + 1) j) ∧
  (∀ k < N, ∀ j, m (k + 1) j = ∑ i, m k i * P k i j)

/-- Lasry–Lions monotonicity condition on `K : Set (ι → ℝ)` for a finite-state coupling or operator
`F : (ι → ℝ) → ι → ℝ`.

Source: a non-strict form of the strong (`γ > 0`) monotonicity conditions of Gomes, Mohr, and
Souza (2010), §2, eq. (9), p. 312, and Gomes, Mohr, and Souza (2013), §2.8, p. 110 (the condition
on `f`). Continuous-space counterpart: the non-strict form of Gomes, Pimentel, and Voskanyan
(2016), §1.1.5, eq. (1.22), p. 13. -/
def IsLasryLionsMonotoneOn {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ ⦃m₁⦄, m₁ ∈ K → ∀ ⦃m₂⦄, m₂ ∈ K →
    0 ≤ ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i)

/-- Strict Lasry–Lions monotonicity on `K : Set (ι → ℝ)` for a finite-state coupling or operator
`F : (ι → ℝ) → ι → ℝ`.

Source: Gomes, Mohr, and Souza (2013), §2.8, p. 110: the strong (`γ > 0`) monotonicity of `f`
there implies this condition. Continuous-space counterpart: Gomes, Pimentel, and Voskanyan
(2016), §1.1.5, eq. (1.22), p. 13. -/
def IsStrictlyLasryLionsMonotoneOn {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ ⦃m₁⦄, m₁ ∈ K → ∀ ⦃m₂⦄, m₂ ∈ K → m₁ ≠ m₂ →
    0 < ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i)

end MFG.FiniteState
