# Report for ABGU-EXAMPLE

## Summary

Proved the stationary instance of Example 2.5 (`ex:smooth_construction`, lines 677–808 of `main.tex`) for Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*, matching the exact signature of `RankingMFPChallenge.Theorems.example_stationary` in `examples/AlmadehBakaryanGomesUcer2026/Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`.

File created:
- `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Example.lean` (namespace `RankingMFPChallenge`).
- `delegated/ABGU-EXAMPLE/PROPOSAL.md` records every theorem name, readable statement, and exact Lean signature.

## What Was Stated and Proved

Mirroring Example 2.5 step by step:
1. `exampleH_hypothesisH` — verifies Assumption 1 (`assump:H`, `HypothesisH exampleH (fun _ p => p)`): $C^1$ regularity of $H$ and $D_p H$, `HasDerivAt` in $p$, superlinearity $H(x, p)/|p| \to \infty$ as $|p| \to \infty$, and $D_{pp} H = 1 > 0$.
2. `exampleDensity_integral` & `exampleDensity_hypothesisData` — verifies $\int_0^x m(y)\,dy = (8 - 3x)x/5$ and Assumption 2 (`assump:positivity`, `HypothesisData exampleDensity exampleDensity`): $C^1$ regularity, positivity on $[0, 1]$, and unit mass.
3. `lagrangian_exampleH` & `DvL_exampleH` — computes $L(x, v) = v^2/2 - (8 - 3x)x/5$ (attained at $p = -v$) and $D_v L(x, v) = v$.
4. `uniqueDiffOn_closedRect`, `partialT_examplePhi`, `partialX_examplePhi` — establishes `UniqueDiffOn ℝ (closedRect T)` for $T > 0$ and computes $\varphi_t = 0$, $\varphi_x = (8 - 6x)/5$ on $[0, 1] \times [0, 1]$.
5. `FjAlong_examplePhi` & `FmAlong_examplePhi` — computes $F_j(x, -\varphi_t, \varphi_x) = 0$ and $F_m(x, -\varphi_t, \varphi_x) = -(8 - 3x)x/5$ on $[0, 1] \times [0, 1]$.
6. `phi0_exampleDensity` — proves $\varphi^0(t, x) = (8 - 3x)x/5$ everywhere.
7. `examplePhi_isClassicalPotential`, `example_stationary`, and `Theorems.example_stationary` — combines the steps to verify `IsClassicalPotential 1 exampleH exampleDensity exampleDensity (fun z => (8 - 3 * z.2) * z.2 / 5)` and the full target conjunction.

## Mathlib / Library Reuse

- Used Mathlib directly (`ContDiff`, `HasDerivAt`, `HasFDerivAt`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `UniqueDiffOn.prod`, `tendsto_norm_cocompact_atTop`, `ciSup_le`, `le_ciSup`).
- Used `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions` unchanged.
- No reusable library mathematics was missing or needed.

## New Definitions

None. No new definitions or structures were introduced.

## Nothing Left Unproved

The entire target theorem and all supporting lemmas are proved with zero `sorry`, zero new axioms, and zero warnings.

## Paper Fidelity / Uncertainties

- Every step of the proof follows Example 2.5 (`ex:smooth_construction`, lines 677–808) directly; no additional hypotheses or gaps were encountered.
- As noted in `TASK.md`, whether this stationary instance is an acceptable representative of Example 2.5 remains a decision for the author.

## Verification

- `cd examples/AlmadehBakaryanGomesUcer2026 && lake build`: **PASSED** (`Build completed successfully (9052 jobs).`, zero errors, zero warnings on `Example.lean` other than the standard Mathlib `module` notice).
- `python3 tools/mfg.py check` (from repository root): **PASSED** (exit code 0):
  - `check_replay: OK (11359 declarations in 472 modules), in 138 s`
  - `check_axioms: OK (10520 declarations)`
  - Both `book_of_results.pdf` and `status_edition.pdf` built cleanly
  - `coherence: 549 notes, 0 problems`
