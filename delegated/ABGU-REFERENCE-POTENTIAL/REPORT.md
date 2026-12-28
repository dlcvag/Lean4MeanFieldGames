# Report for ABGU-REFERENCE-POTENTIAL

## Summary

Proved all elementary properties of the reference potential `phi0 T m₀ mT` under `HypothesisData m₀ mT` and `0 < T` for Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games* (`defining phi^0`, line 319; remark after Assumption 2, lines 468–489; Definition 1.4, line 373; and boundary computations in Lemma 2.4, lines 553–570).

Files created:
- `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/ReferencePotential.lean` (namespace `RankingMFPChallenge`).
- `delegated/ABGU-REFERENCE-POTENTIAL/PROPOSAL.md` records all theorem names, readable statements, and exact Lean signatures.

## What Was Stated and Proved

1. **Rectangle geometry & boundary characterization:**
   - `uniqueDiffOn_closedRect_of_pos`: `UniqueDiffOn ℝ (closedRect T)` for `0 < T`.
   - `mem_boundaryRect_iff`: for `z ∈ closedRect T`, `z ∈ boundaryRect T ↔ z.1 = 0 ∨ z.1 = T ∨ z.2 = 0 ∨ z.2 = 1`.
   - `boundaryRect_eq_union`: for `0 < T`, `boundaryRect T` is the union of the four sides `{0} × [0,1]`, `{T} × [0,1]`, `[0,T] × {0}`, and `[0,T] × {1}`.
2. **Regularity:**
   - `contDiffOn_phi0`: `ContDiffOn ℝ 2 (phi0 T m₀ mT) (closedRect T)` under `HypothesisData m₀ mT`.
   - Proved by extending each `C¹([0, 1])` density continuously via clamping to `[0, 1]` to apply Mathlib's `intervalIntegral.integral_hasDerivAt_right`, yielding `HasDerivWithinAt` on `[0, 1]` and `ContDiffOn ℝ 2` via `contDiffOn_succ_iff_derivWithin`.
3. **Partial derivatives on `closedRect T`:**
   - `partialX_phi0`: `partialX T (phi0 T m₀ mT) z = (T - z.1) / T * m₀ z.2 + z.1 / T * mT z.2`.
   - `partialT_phi0`: `partialT T (phi0 T m₀ mT) z = ((∫ y in (0 : ℝ)..z.2, mT y) - ∫ y in (0 : ℝ)..z.2, m₀ y) / T`.
4. **Positivity and uniform bounds:**
   - `partialX_phi0_pos`: `0 < partialX T (phi0 T m₀ mT) z` on `closedRect T`.
   - `partialX_phi0_bounds`: `∃ c C : ℝ, 0 < c ∧ ∀ z ∈ closedRect T, c ≤ partialX T (phi0 T m₀ mT) z ∧ partialX T (phi0 T m₀ mT) z ≤ C` (via compactness of `[0, 1]` and convex combinations).
5. **Boundary values and vanishing lateral time derivative:**
   - `phi0_at_zero_x`, `phi0_at_one_x`, `phi0_at_zero_t`, `phi0_at_T_t`.
   - `partialT_phi0_at_zero_x`, `partialT_phi0_at_one_x`.
6. **Test potential admissibility:**
   - `isTestPotential_phi0`: `IsTestPotential T m₀ mT (phi0 T m₀ mT)`.

## Mathlib / Library Reuse

- Used Mathlib directly (`contDiffOn_succ_iff_derivWithin`, `intervalIntegral.integral_hasDerivAt_right`, `UniqueDiffOn.prod`, `isCompact_Icc.exists_isMinOn`, `isCompact_Icc.exists_isMaxOn`, `HasFDerivWithinAt`).
- Used `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions` unchanged.
- Note: `contDiffOn_primitive_Icc` (a 1D primitive of a `C¹` function on `[0, 1]` is `C²` on `[0, 1]`) is short (~25 lines) and kept private here; it could optionally be generalized to `AnalysisBase` later if needed elsewhere.

## New Definitions

None. No new definitions or structures were introduced.

## Nothing Left Unproved

All six requested groups of properties are proved with zero `sorry`, zero new axioms, and zero linter warnings.

## Verification

- `cd examples/AlmadehBakaryanGomesUcer2026 && lake build`: **PASSED** (`Build completed successfully (9052 jobs).`, zero warnings on `ReferencePotential.lean` other than the standard Mathlib `module` notice).
- `python3 tools/mfg.py check` (from repository root): **PASSED** (exit code 0):
  - `check_replay: OK (11368 declarations in 472 modules), in 86 s`
  - `check_axioms: OK (10529 declarations)`
  - Both `book_of_results.pdf` and `status_edition.pdf` built cleanly
  - `coherence: 549 notes, 0 problems`
