/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: The forward Kolmogorov equation on a finite state space

Targets from `MFG.FiniteState.Kolmogorov`: the probability simplex, the weak form of the generator,
conservation of mass, positivity and invariance of the simplex for the forward Kolmogorov equation,
and its discrete-time step.
-/

open scoped BigOperators Topology

open Set Filter

namespace MFG.FiniteState

/-- The probability simplex `ProbSimplex ι` in `ι → ℝ` is compact and convex.

Source: Gomes, Mohr, and Souza (2010), §2, p. 310; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem isCompact_and_convex_probSimplex (ι : Type*) [Fintype ι] :
    IsCompact (ProbSimplex ι) ∧ Convex ℝ (ProbSimplex ι) := by
  sorry

/-- Pushing forward a probability distribution `m ∈ ProbSimplex ι` by a row-stochastic Markov
kernel `P` preserves `ProbSimplex ι`.

Source: Gomes, Mohr, and Souza (2010), §2, eq. (2), p. 311. -/
theorem markovKernel_pushforward_mem_probSimplex {ι : Type*} [Fintype ι]
    {P : ι → ι → ℝ} (hP : IsMarkovKernel P) {m : ι → ℝ} (hm : m ∈ ProbSimplex ι) :
    (fun j => ∑ i, m i * P i j) ∈ ProbSimplex ι := by
  sorry

/-- Adjoint (weak) generator identity for a Markov rate matrix: pairing the forward Kolmogorov
drift `i ↦ ∑ j, m j * Q j i` against any test vector `φ : ι → ℝ` equals the state-difference
pairing `∑ j, m j * ∑ i, Q j i * (φ i - φ j)`.

Source: Gomes, Mohr, and Souza (2013), §2, p. 104 (finite-state counterpart of Gomes, Pimentel,
and Voskanyan 2016, §1.1.2, Proposition 1.2, printed p. 11). -/
theorem sum_mul_markovRateMatrix_eq_sum_stateDiff {ι : Type*} [Fintype ι]
    {Q : ι → ι → ℝ} (hQ : IsMarkovRateMatrix Q) (m φ : ι → ℝ) :
    ∑ i, (∑ j, m j * Q j i) * φ i =
      ∑ j, m j * ∑ i, Q j i * stateDiff φ j i := by
  sorry

/-- Conservation of total mass along solutions of the forward Kolmogorov ODE when all rows of `Q t`
sum to zero.

Source: Gomes, Pimentel, and Voskanyan (2016), §4.1, Proposition 4.1 (finite-state counterpart),
printed p. 35; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem kolmogorov_sum_eq_initial {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hRow : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∑ i, Q t j i = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∑ i, m t i = ∑ i, m₀ i := by
  sorry

/-- Preservation of componentwise nonnegativity along solutions of the forward Kolmogorov ODE
driven by Markov rate matrices (`Q t j i ≥ 0` for `j ≠ i` and `∑ i, Q t j i = 0`).

Source: Gomes, Pimentel, and Voskanyan (2016), §4.1, Proposition 4.3 (finite-state counterpart),
printed p. 36; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem kolmogorov_nonneg {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (_hT : 0 ≤ T)
    (hm₀ : ∀ i, 0 ≤ m₀ i)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (Q t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ i, 0 ≤ m t i := by
  sorry

/-- Invariance of `ProbSimplex ι` along solutions of the forward Kolmogorov ODE driven by Markov
rate matrices.

Note: Unlike the scratch signature in `docs/FINITE_STATE_PLAN.md` §3.2 (which assumed componentwise
nonnegativity `hNonneg` on `[0, T]`), this theorem deduces nonnegativity directly from
`m₀ ∈ ProbSimplex ι` and `IsMarkovRateMatrix (Q t)` via `kolmogorov_nonneg`, matching Propositions
4.1 and 4.3 of Gomes, Pimentel, and Voskanyan (2016), printed pp. 35–36.

Source: Gomes, Pimentel, and Voskanyan (2016), §4.1, Propositions 4.1 and 4.3 (finite-state
counterparts), printed pp. 35–36; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem kolmogorov_mem_probSimplex {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hm₀ : m₀ ∈ ProbSimplex ι)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (Q t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    m t ∈ ProbSimplex ι := by
  sorry

end MFG.FiniteState
