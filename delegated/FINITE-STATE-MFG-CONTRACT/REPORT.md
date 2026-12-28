# Report: `FINITE-STATE-MFG-CONTRACT`

## Summary

- **Vault notes written:** 33 (11 definition notes and 22 theorem notes), matching all 33 names in `TASK.md` / `packet.toml` and all 33 public declarations across the 6 proved Lean modules 1-to-1.
- **Challenge modules written and built:** 1 (`Challenges.MFG.FiniteState.Verification` with `Challenges/MFG/FiniteState/Verification.json`), containing the single theorem (`MFG.FiniteState.discrete_time_verification_eq_cost`) whose signature depends only on Mathlib.
- **Challenge-blocked theorems:** 21 of the 22 proved theorems depend on one or more of the 11 definitions in `lean/MFG/FiniteState/Basic.lean`, which currently live outside `Spec/` and `Interface/`. Per `TASK.md`, those definitions were neither moved nor copied, the 21 blocked theorems were omitted from challenges (and their notes omit the `challenge` field), and no empty challenge files were created for the other 5 modules.
- **Files under `lean/` modified:** None.

---

## Vault Notes Written (33)

### `vault/MFG/FiniteState/` (24 notes)

**Definitions (`lean/MFG/FiniteState/Basic.lean`, 11 notes, no `challenge` field):**
1. `vault/MFG/FiniteState/Finite-State-Probability-Simplex.md` → `MFG.FiniteState.ProbSimplex`
2. `vault/MFG/FiniteState/Finite-State-Difference-Vector.md` → `MFG.FiniteState.stateDiff`
3. `vault/MFG/FiniteState/Markov-Transition-Rate-Matrix.md` → `MFG.FiniteState.IsMarkovRateMatrix`
4. `vault/MFG/FiniteState/Discrete-Time-Markov-Kernel.md` → `MFG.FiniteState.IsMarkovKernel`
5. `vault/MFG/FiniteState/Finite-State-Kolmogorov-Solution.md` → `MFG.FiniteState.IsKolmogorovSolution`
6. `vault/MFG/FiniteState/Continuous-Time-Finite-State-MFG-Solution.md` → `MFG.FiniteState.IsFiniteStateMFGSolution`
7. `vault/MFG/FiniteState/Stationary-Ergodic-Finite-State-MFG-Solution.md` → `MFG.FiniteState.IsStationaryErgodicMFGSolution`
8. `vault/MFG/FiniteState/Stationary-Discounted-Finite-State-MFG-Solution.md` → `MFG.FiniteState.IsStationaryDiscountedMFGSolution`
9. `vault/MFG/FiniteState/Discrete-Time-Finite-State-MFG-Solution.md` → `MFG.FiniteState.IsDiscreteTimeMFGSolution`
10. `vault/MFG/FiniteState/Finite-State-Lasry-Lions-Monotone-On.md` → `MFG.FiniteState.IsLasryLionsMonotoneOn`
11. `vault/MFG/FiniteState/Finite-State-Strictly-Lasry-Lions-Monotone-On.md` → `MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn`

**Theorems from `lean/MFG/FiniteState/Kolmogorov.lean` (6 notes, no `challenge` field):**
12. `vault/MFG/FiniteState/ProbSimplex-Compact-And-Convex.md` → `MFG.FiniteState.isCompact_and_convex_probSimplex`
13. `vault/MFG/FiniteState/Markov-Kernel-Pushforward-Mem-ProbSimplex.md` → `MFG.FiniteState.markovKernel_pushforward_mem_probSimplex`
14. `vault/MFG/FiniteState/Markov-Rate-Matrix-Weak-Generator-Identity.md` → `MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff`
15. `vault/MFG/FiniteState/Kolmogorov-Mass-Conservation.md` → `MFG.FiniteState.kolmogorov_sum_eq_initial`
16. `vault/MFG/FiniteState/Kolmogorov-Positivity-Preservation.md` → `MFG.FiniteState.kolmogorov_nonneg`
17. `vault/MFG/FiniteState/Kolmogorov-ProbSimplex-Invariance.md` → `MFG.FiniteState.kolmogorov_mem_probSimplex`

**Theorems from `lean/MFG/FiniteState/Verification.lean` (4 notes; 1 with `challenge` field):**
18. `vault/MFG/FiniteState/Discrete-Time-Verification-Lower-Bound.md` → `MFG.FiniteState.discrete_time_verification_le_cost` (no `challenge`)
19. `vault/MFG/FiniteState/Discrete-Time-Verification-Equality.md` → `MFG.FiniteState.discrete_time_verification_eq_cost` (**`challenge: "Challenges.MFG.FiniteState.Verification"`**)
20. `vault/MFG/FiniteState/Continuous-Time-Verification-Lower-Bound.md` → `MFG.FiniteState.verification_le_cost_of_hj_solution` (no `challenge`)
21. `vault/MFG/FiniteState/Continuous-Time-Verification-Optimal-Feedback-Equality.md` → `MFG.FiniteState.verification_eq_cost_of_optimal_feedback` (no `challenge`)

**Theorems from `lean/MFG/FiniteState/Existence.lean` (3 notes, no `challenge` field):**
22. `vault/MFG/FiniteState/Prob-Simplex-Variational-Equilibrium-Exists.md` → `MFG.FiniteState.exists_probSimplex_variational_equilibrium`
23. `vault/MFG/FiniteState/Prob-Simplex-Variational-Equilibrium-Exists-Unique-Strict-Mono.md` → `MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono`
24. `vault/MFG/FiniteState/Prob-Simplex-Contraction-Fixed-Point-Exists-Unique.md` → `MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith`

### `vault/MFG/Uniqueness/` (5 notes)

**Theorems from `lean/MFG/Uniqueness/FiniteState.lean` (5 notes, no `challenge` field):**
25. `vault/MFG/Uniqueness/Stationary-Ergodic-Finite-State-Duality-Identity.md` → `MFG.Uniqueness.stationary_ergodic_duality_identity`
26. `vault/MFG/Uniqueness/Stationary-Ergodic-Finite-State-Unique-Distribution-And-Hbar.md` → `MFG.Uniqueness.stationary_ergodic_unique_distribution_and_hbar`
27. `vault/MFG/Uniqueness/Stationary-Discounted-Finite-State-Unique.md` → `MFG.Uniqueness.stationary_discounted_unique_of_lasryLions`
28. `vault/MFG/Uniqueness/Discrete-Time-Finite-State-MFG-Unique.md` → `MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions`
29. `vault/MFG/Uniqueness/Continuous-Time-Finite-State-MFG-Unique.md` → `MFG.Uniqueness.continuous_time_mfg_unique_of_lasryLions`

### `vault/MFG/Potential/` (4 notes)

**Theorems from `lean/MFG/Potential/FiniteState.lean` (4 notes, no `challenge` field):**
30. `vault/MFG/Potential/Potential-Simplex-Minimizer-And-VI.md` → `MFG.Potential.exists_potential_minimizer_and_vi`
31. `vault/MFG/Potential/Potential-Simplex-VI-Iff-KKT-On-Support.md` → `MFG.Potential.potential_vi_iff_kkt_on_support`
32. `vault/MFG/Potential/Potential-Finite-State-Total-Hamiltonian-Deriv-Zero.md` → `MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero`
33. `vault/MFG/Potential/Potential-Finite-State-Total-Hamiltonian-Conservation.md` → `MFG.Potential.totalHamiltonian_eq_initial`

---

## Unmatched Note Names and Unallocated Headline Results

- **Note names matching no declaration:** None. All 33 filenames listed in `TASK.md` correspond 1-to-1 to the 11 definitions and 22 public theorems across the 6 modules.
- **Headline results in the 6 modules with no note name:** None. All other declarations in the 6 modules are `private lemma`s.

---

## Challenges Written, Built, and Blocked

### Challenge Written and Built

- **`Challenges/MFG/FiniteState/Verification.lean`** and **`Challenges/MFG/FiniteState/Verification.json`**
  - Target: `MFG.FiniteState.discrete_time_verification_eq_cost`
  - Built with `lake build Challenges.MFG.FiniteState.Verification` — succeeded (`Build completed successfully (9050 jobs)`), with only the expected `sorry` and module-system warnings.

### Blocking Definitions Outside `Spec/` and `Interface/`

All 11 finite-state specification definitions currently live in `lean/MFG/FiniteState/Basic.lean` (there is no `lean/MFG/Spec/` yet):

- `MFG.FiniteState.ProbSimplex`
- `MFG.FiniteState.stateDiff`
- `MFG.FiniteState.IsMarkovRateMatrix`
- `MFG.FiniteState.IsMarkovKernel`
- `MFG.FiniteState.IsKolmogorovSolution`
- `MFG.FiniteState.IsFiniteStateMFGSolution`
- `MFG.FiniteState.IsStationaryErgodicMFGSolution`
- `MFG.FiniteState.IsStationaryDiscountedMFGSolution`
- `MFG.FiniteState.IsDiscreteTimeMFGSolution`
- `MFG.FiniteState.IsLasryLionsMonotoneOn`
- `MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn`

Once the owner promotes these 11 definitions to `lean/MFG/Spec/` (e.g., `lean/MFG/Spec/FiniteState.lean`), the remaining 21 theorems can be added to challenges.

### Modules / Theorems Omitted from Challenges

- **`lean/MFG/FiniteState/Basic.lean`** (no challenge file created): contains only the 11 definitions and 0 theorems.
- **`lean/MFG/FiniteState/Kolmogorov.lean`** (no challenge file created; all 6 theorems blocked):
  - `isCompact_and_convex_probSimplex` — blocked by `ProbSimplex`
  - `markovKernel_pushforward_mem_probSimplex` — blocked by `IsMarkovKernel`, `ProbSimplex`
  - `sum_mul_markovRateMatrix_eq_sum_stateDiff` — blocked by `IsMarkovRateMatrix`, `stateDiff`
  - `kolmogorov_sum_eq_initial` — blocked by `IsKolmogorovSolution`
  - `kolmogorov_nonneg` — blocked by `IsKolmogorovSolution`, `IsMarkovRateMatrix`
  - `kolmogorov_mem_probSimplex` — blocked by `ProbSimplex`, `IsKolmogorovSolution`, `IsMarkovRateMatrix`
- **`lean/MFG/FiniteState/Verification.lean`** (3 of 4 theorems omitted from `Challenges.MFG.FiniteState.Verification`):
  - `discrete_time_verification_le_cost` — blocked by `IsMarkovKernel`
  - `verification_le_cost_of_hj_solution` — blocked by `stateDiff`, `IsKolmogorovSolution`, `IsMarkovRateMatrix`
  - `verification_eq_cost_of_optimal_feedback` — blocked by `stateDiff`, `IsKolmogorovSolution`, `IsMarkovRateMatrix`
- **`lean/MFG/Uniqueness/FiniteState.lean`** (no challenge file created; all 5 theorems blocked):
  - `stationary_ergodic_duality_identity` — blocked by `IsStationaryErgodicMFGSolution`, `stateDiff`
  - `stationary_ergodic_unique_distribution_and_hbar` — blocked by `IsStationaryErgodicMFGSolution`, `IsStrictlyLasryLionsMonotoneOn`, `ProbSimplex`
  - `stationary_discounted_unique_of_lasryLions` — blocked by `IsStationaryDiscountedMFGSolution`, `IsMarkovRateMatrix`, `IsStrictlyLasryLionsMonotoneOn`, `ProbSimplex`
  - `discrete_time_mfg_unique_of_lasryLions` — blocked by `IsDiscreteTimeMFGSolution`, `ProbSimplex`, `IsLasryLionsMonotoneOn`
  - `continuous_time_mfg_unique_of_lasryLions` — blocked by `IsFiniteStateMFGSolution`, `ProbSimplex`, `IsMarkovRateMatrix`, `IsStrictlyLasryLionsMonotoneOn`, `IsLasryLionsMonotoneOn`
- **`lean/MFG/Potential/FiniteState.lean`** (no challenge file created; all 4 theorems blocked):
  - `exists_potential_minimizer_and_vi` — blocked by `ProbSimplex`
  - `potential_vi_iff_kkt_on_support` — blocked by `ProbSimplex`
  - `hasDerivWithinAt_totalHamiltonian_zero` — blocked by `IsFiniteStateMFGSolution`, `stateDiff`
  - `totalHamiltonian_eq_initial` — blocked by `IsFiniteStateMFGSolution`, `stateDiff`
- **`lean/MFG/FiniteState/Existence.lean`** (no challenge file created; all 3 theorems blocked):
  - `exists_probSimplex_variational_equilibrium` — blocked by `ProbSimplex`, `IsLasryLionsMonotoneOn`
  - `existsUnique_probSimplex_variational_equilibrium_of_strictMono` — blocked by `ProbSimplex`, `IsStrictlyLasryLionsMonotoneOn`
  - `existsUnique_probSimplex_fixedPoint_of_contractingWith` — blocked by `ProbSimplex`

---

## Vacuity, Source-Fidelity, and Verification Checks

- **Note & Statement validation:** All 33 notes were checked with `tools/project.py` (`load_notes`) and `tools/book.py` (`check_statement`), confirming valid JSON-per-line front matter, no `task` field, `authored_by: ["antigravity"]`, valid `bibliography/mfgv10_nn.bib` keys (`GPV`, `gomesDiscreteTimeFinite2010`, `gomesContinuousTimeFinite2013`, `gomes2011`, `ferreiraSolvingMeanFieldGames2025`), zero LaTeX/Markdown `Statement` violations, valid `[[Note-Name]]` links covering every project definition used in each Lean signature, and exact 1-to-1 coverage of all 33 public Lean declarations.
- **Vacuity audit:** No theorem is vacuous or false. Specifically:
  - All continuous-time derivatives use `HasDerivWithinAt` on `Icc 0 T` and all Fréchet derivatives in `MFG.Potential` use `HasFDerivWithinAt`, avoiding `deriv = 0` / `fderiv = 0` vacuity.
  - Both continuous-time verification theorems explicitly assume `IntervalIntegrable`, avoiding Bochner-integral `∫ = 0` vacuity.
  - All existence theorems assume `[Nonempty ι]`, avoiding empty-simplex vacuity.
  - Minor edge cases documented in individual `Fidelity` sections:
    - In `IsKolmogorovSolution` and `IsFiniteStateMFGSolution`, `HasDerivWithinAt` on `Icc 0 T` is vacuous for $T < 0$ and degenerate at $T = 0$ (where `Icc 0 0 = {0}`); all theorems using these predicates assume $0 \le T$ (or `t ∈ Icc 0 T`, which implies $0 \le T$), and at $T = 0$ their conclusions reduce cleanly to the initial/terminal conditions.
    - In `existsUnique_probSimplex_fixedPoint_of_contractingWith`, `dist` on `ι → ℝ` is Mathlib's supremum metric `Pi.pseudoMetricSpace` ($d(m_1, m_2) = \max_{i \in \iota} \lvert m_{1,i} - m_{2,i} \rvert$), which is explicitly stated in the note's `Statement` and `Fidelity`.
- **Bibliography keys:** All 5 cited sources exist in `bibliography/mfgv10_nn.bib`; no keys were missing or invented.
- **Open items / uncertainties:** None beyond the pending owner promotion of the 11 definitions in `lean/MFG/FiniteState/Basic.lean` to `lean/MFG/Spec/` so that the remaining 21 theorems can receive challenges.
