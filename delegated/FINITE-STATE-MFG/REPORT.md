# Report: `FINITE-STATE-MFG` — Finite-State Mean-Field Games

## 1. Summary

All five deliverable groups (`Groups 1, 2, 3, 5, and 4`) of `docs/FINITE_STATE_PLAN.md` are fully
implemented and proved with zero `sorry`s and standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Full verification passed:

- `lake build MFG.FiniteState.Basic MFG.FiniteState.Kolmogorov MFG.FiniteState.Verification MFG.Uniqueness.FiniteState MFG.FiniteState.Existence MFG.Potential.FiniteState check_axioms`
- `lake exe check_axioms` on all six new modules (`check_axioms: OK (111 declarations)`)
- `python3 tools/mfg.py check` (`check_replay: OK (6913 declarations in 278 modules)`,
  `check_axioms: OK`, `coherence: 430 notes, 0 problems`)

Per `AGENTS.md` and `TASK.md`, these results are **implemented** (compiled, kernel-replayed, and
axiom-checked); challenges, vault notes, and reviews are not created in this delegated packet, and
proposed specification definitions are placed in `lean/MFG/FiniteState/Basic.lean` awaiting owner
approval for promotion to `lean/MFG/Spec/`.

---

## 2. What Was Stated and Proved

Exact Lean signatures and proposed note names are recorded in `docs/proposals/FINITE-STATE-MFG.md`.

### Group 1 — Probability Simplex & Forward Kolmogorov Evolution (`lean/MFG/FiniteState/Kolmogorov.lean`)
1. `MFG.FiniteState.isCompact_and_convex_probSimplex`: `ProbSimplex ι` is compact and convex in
   `ι → ℝ`.
2. `MFG.FiniteState.markovKernel_pushforward_mem_probSimplex`: discrete-time Markov transition
   kernels preserve `ProbSimplex ι`.
3. `MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff`: weak (adjoint) generator identity
   pairing the Kolmogorov drift against any test vector in terms of `stateDiff`.
4. `MFG.FiniteState.kolmogorov_sum_eq_initial`: conservation of total mass `∑ i, m t i = ∑ i, m₀ i`
   on `[0, T]` along forward Kolmogorov trajectories with zero-row-sum rates.
5. `MFG.FiniteState.kolmogorov_nonneg`: componentwise nonnegativity preservation `0 ≤ m t i` on
   `[0, T]` for forward Kolmogorov trajectories driven by Markov rate matrices.
6. `MFG.FiniteState.kolmogorov_mem_probSimplex`: full invariance of `ProbSimplex ι` on `[0, T]`
   (deducing nonnegativity from `kolmogorov_nonneg` rather than assuming `hNonneg` a priori).

### Group 2 — Verification Theorems (`lean/MFG/FiniteState/Verification.lean`)
7. `MFG.FiniteState.discrete_time_verification_le_cost`: discrete-time Bellman verification lower
   bound on horizon `N`.
8. `MFG.FiniteState.discrete_time_verification_eq_cost`: discrete-time Bellman verification equality
   along an optimal feedback Markov kernel sequence.
9. `MFG.FiniteState.verification_le_cost_of_hj_solution`: continuous-time Hamilton–Jacobi
   verification lower bound along any Kolmogorov trajectory driven by Markov rate matrices.
10. `MFG.FiniteState.verification_eq_cost_of_optimal_feedback`: continuous-time Hamilton–Jacobi
    verification equality when the feedback transition rate attains equality in the Legendre–Fenchel
    relation.

### Group 3 — Lasry–Lions Duality & Uniqueness (`lean/MFG/Uniqueness/FiniteState.lean`)
11. `MFG.Uniqueness.stationary_ergodic_duality_identity`: cross-testing duality identity for two
    stationary ergodic solutions `(u₁, m₁, Hbar₁)` and `(u₂, m₂, Hbar₂)`.
12. `MFG.Uniqueness.stationary_ergodic_unique_distribution_and_hbar`: uniqueness of `(m, Hbar)` for
    the stationary ergodic finite-state MFG system under convex Hamiltonians and strict Lasry–Lions
    monotonicity.
13. `MFG.Uniqueness.stationary_discounted_unique_of_lasryLions`: uniqueness of `(m, u)` for the
    stationary discounted (`β > 0`) finite-state MFG system.
14. `MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions`: uniqueness of `(m, u)` on `{0, …, N}`
    for the horizon-`N` discrete-time finite-state MFG system.
15. `MFG.Uniqueness.continuous_time_mfg_unique_of_lasryLions`: uniqueness of `(m, u)` on `[0, T]`
    for the continuous-time finite-state MFG ODE system.

### Group 5 — Existence via Monotone VIs & Contractions (`lean/MFG/FiniteState/Existence.lean`)
16. `MFG.FiniteState.exists_probSimplex_variational_equilibrium`: existence of a strong variational
    inequality equilibrium on `ProbSimplex ι` for any continuous Lasry–Lions monotone operator,
    proved via `AnalysisBase.Monotone.exists_weak_vi_convexHull` and
    `AnalysisBase.Monotone.strong_vi_of_weak_vi` (requiring no Brouwer fixed-point theorem).
17. `MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono`: existence and
    uniqueness of the simplex variational equilibrium under strict Lasry–Lions monotonicity.
18. `MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith`: existence and
    uniqueness of a fixed-point equilibrium on `ProbSimplex ι` for a `K`-Lipschitz self-map with
    `K < 1` via Banach's contraction mapping theorem on the complete subspace `ProbSimplex ι`.

### Group 4 — Potential Finite-State MFGs & Hamiltonian Conservation (`lean/MFG/Potential/FiniteState.lean`)
19. `MFG.Potential.exists_potential_minimizer_and_vi`: existence of a minimizer `m_star` on
    `ProbSimplex ι` for a continuous potential `Φ` together with the first-order simplex variational
    inequality `0 ≤ ∑ i, F m_star i * (ν i - m_star i)`.
20. `MFG.Potential.potential_vi_iff_kkt_on_support`: equivalence between the simplex variational
    inequality and the KKT active-support conditions (`F m_star i = λ` when `0 < m_star i` and
    `λ ≤ F m_star i` when `m_star i = 0`, where `λ = ∑ j, m_star j * F m_star j`).
21. `MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero`: vanishing time derivative of the total
    Hamiltonian `(∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)` along smooth solutions of
    autonomous potential finite-state MFGs via the Fréchet chain rule.
22. `MFG.Potential.totalHamiltonian_eq_initial`: conservation of the total Hamiltonian on `[0, T]`.

---

## 3. What Mathlib and `lean/` Already Had

- **Probability simplex in `lean/AnalysisBase/Monotone/VariationalInequality.lean`:**
  `AnalysisBase.Monotone.simplex` is definitionally identical to `MFG.FiniteState.ProbSimplex`, with
  `isCompact_simplex`, `convex_simplex`, and `single_mem_simplex` already proved there. (Mathlib's
  `stdSimplex` is deprecated in v4.35.0 in favor of the `Finsupp`-based `Convexity.StdSimplex`.)
  `isCompact_and_convex_probSimplex` is kept as the Group 1 target in
  `lean/MFG/FiniteState/Kolmogorov.lean` without pulling `AnalysisBase.Monotone` into basic
  Kolmogorov imports; when `ProbSimplex` is promoted to `Spec/`, the owner may unify it with
  `AnalysisBase.Monotone.simplex`.
- **Monotone variational inequalities (`lean/AnalysisBase/Monotone/VariationalInequality.lean`):**
  `exists_weak_vi_convexHull` (proved from Mathlib's `Sion.exists_isSaddlePointOn`) and
  `strong_vi_of_weak_vi` directly powered `exists_probSimplex_variational_equilibrium` in Group 5.
- **Calculus, FTC, and contractions in Mathlib:**
  - `monotoneOn_of_hasDerivWithinAt_nonneg` and `antitoneOn_of_hasDerivWithinAt_nonpos` (for mass
    conservation, Lasry–Lions ODE duality monotonicity, and Hamiltonian conservation).
  - `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico` (eliminating redundant continuity
    and pairing-integrability hypotheses in Group 2).
  - `hasDerivWithinAt_pi` and `HasFDerivWithinAt.comp_hasDerivWithinAt` (for the Fréchet chain rule
    in Group 4).
  - `IsCompact.exists_isMinOn` and `IsCompact.exists_isMaxOn` (for potential minimization in Group 4
    and parabolic HJ comparison in Group 3).
  - `ContractingWith.fixedPoint`, `fixedPoint_isFixedPt`, and `fixedPoint_unique` (for Group 5).

---

## 4. What Is Left Out

Nothing from `docs/FINITE_STATE_PLAN.md` (Groups 1–5, all 22 theorems and 11 definitions) was left
out. General non-monotone arbitrary-horizon existence via Brouwer's or Schauder's fixed-point
theorem was already excluded by `docs/FINITE_STATE_PLAN.md` §1.2(6) and §2.5 because Brouwer and
Schauder fixed-point theorems are not in Mathlib v4.35.0.

---

## 5. New Definitions Requiring Owner Approval

All 11 definitions in `lean/MFG/FiniteState/Basic.lean` belong in `lean/MFG/Spec/FiniteState/Basic.lean`
and require owner approval before promotion to `Spec/` and creation of `Challenges/`:

1. `MFG.FiniteState.ProbSimplex`
2. `MFG.FiniteState.stateDiff`
3. `MFG.FiniteState.IsMarkovRateMatrix`
4. `MFG.FiniteState.IsMarkovKernel`
5. `MFG.FiniteState.IsKolmogorovSolution`
6. `MFG.FiniteState.IsFiniteStateMFGSolution`
7. `MFG.FiniteState.IsStationaryErgodicMFGSolution`
8. `MFG.FiniteState.IsStationaryDiscountedMFGSolution`
9. `MFG.FiniteState.IsDiscreteTimeMFGSolution`
10. `MFG.FiniteState.IsLasryLionsMonotoneOn`
11. `MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn`

---

## 6. Findings, Refinements, and Open Points for Owner Review

1. **Counterexample to value-function uniqueness without off-diagonal rate nonnegativity (Finding F1):**
   In `docs/FINITE_STATE_PLAN.md` §3.2, `continuous_time_mfg_unique_of_lasryLions` assumed only zero
   row sums (`hRow`) rather than `IsMarkovRateMatrix`. At unpopulated states (`m₁ j = m₂ j = 0`),
   the Lasry–Lions duality identity vanishes identically, and without `0 ≤ Q j p i` (`j ≠ i`) the HJ
   comparison principle fails—admitting explicit 2-state counterexamples to `u₁ = u₂` in both the
   stationary discounted and continuous-time settings (documented in
   `docs/proposals/FINITE-STATE-MFG.md`, Finding F1). Replacing `hRow` with `IsMarkovRateMatrix`
   matches Gomes, Mohr, and Souza (2013) and also removes `hStrictConvex`, `hCont`, and `hInt`.
2. **Fréchet chain rule on subspaces in Group 4 (Finding F2):**
   In `hasDerivWithinAt_totalHamiltonian_zero` and `totalHamiltonian_eq_initial`, the pre-composed
   hypotheses `hChainH` and `hChainΦ` from the plan's scratch snippet were replaced by genuine
   `HasFDerivWithinAt` gradient hypotheses restricted to `{q | q i = 0}` (for `H₀ i`) and
   `{μ | ∑ i, μ i = ∑ i, m₀ i}` (for `Φ`). This uses both ODEs in `IsFiniteStateMFGSolution` while
   supporting off-diagonal Hamiltonians (`∂H₀_i/∂p_i = 0 ≠ -Q_{ii}`) and simplex potentials such as
   Gibbs entropy `Φ(m) = ∑ i, m_i log m_i` with `F_i(m) = log m_i`.
3. **Unavailability of 2010/2011/2013 paper PDFs in `literature/papers/`:**
   As noted in `docs/FINITE_STATE_PLAN.md` §1.1, `literature/books/GomesPimentelVoskanyan2016.pdf`
   and `literature/papers/FerreiraGomesUcer2025/` are locally present and were checked directly
   (including printed page numbers), whereas PDFs for `gomesDiscreteTimeFinite2010`, `gomes2011`, and
   `gomesContinuousTimeFinite2013` are not stored in `literature/papers/`; their equation/theorem
   labels and page ranges follow `bibliography/mfgv10_nn.bib` and `docs/FINITE_STATE_PLAN.md` and
   should be double-checked against those reprints during human review.
