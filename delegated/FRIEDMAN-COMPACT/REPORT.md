# Report: FRIEDMAN-COMPACT

## Summary

All four requested theorems from Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`, Dover 1982), Chapter 5, Sections 5.1–5.2 (printed pp. 186–193; PDF pp. 97–100, together with the standing scalar-field, weak-convergence, adjoint, and annihilator definitions in Chapter 4, printed pp. 123–125, 161, 172–175), were inspected directly on the scanned pages and compared against `CompactOperators.lean`, `CompactOperatorBasics.lean`, `SpectralCompact.lean`, `ClosedRange.lean`, `Annihilators.lean`, and Mathlib.

Each of the four results either was completely absent from `lean/` and Mathlib (Theorem 5.1.1, and part (b) of Theorem 5.2.4) or held in strictly greater generality / sharper non-vacuous form in Friedman than in `CompactOperators.lean` (normed rather than Banach domain in Theorem 5.1.4; arbitrary nonzero scalar $\mu \ne 0$, explicit `FiniteDimensional` on the dual kernel, and real-or-complex scalars `[RCLike 𝕜]` in Theorems 5.1.4, 5.2.4, and 5.2.9). All four were therefore stated and proved in full Friedman generality without `sorry` or nonstandard axioms in `lean/AnalysisBase/FunctionalAnalysis/CompactComplements.lean` (`namespace AnalysisBase.FunctionalAnalysis`), with matching proposed note specifications in `docs/proposals/FRIEDMAN-COMPACT.md`.

## What Was Stated and Proved

1. **Friedman, Theorem 5.1.1 (printed p. 186) — `tendsto_of_isCompactOperator_of_weakly_tendsto` (proposed note `Compact-Operator-Weak-To-Norm`):**
   - For normed spaces `X`, `Y` over `𝕜` (`[RCLike 𝕜]`, neither assumed complete) and a compact operator `T : X →L[𝕜] Y` (`IsCompactOperator T`), if `x : ℕ → X` converges weakly to `x₀ : X` (`∀ f : StrongDual 𝕜 X, Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀))`), then `Filter.Tendsto (fun n => T (x n)) Filter.atTop (nhds (T x₀))`.
   - Proved by bounding `Set.range x` via `banach_steinhaus` on the complete dual `StrongDual 𝕜 X` along `NormedSpace.inclusionInDoubleDualLi 𝕜`, extracting a norm-convergent subsequence inside a compact container (`IsCompactOperator.image_subset_compact_of_bounded`), and identifying any subsequential limit with `T x₀` using `exists_dual_vector 𝕜`.

2. **Friedman, Theorem 5.1.4 (printed p. 187, Schauder's theorem) — `isCompactOperator_iff_isCompactOperator_precomp` (proposed note `Schauder-Compact-Adjoint-Normed`):**
   - For a **normed** space `X` (not assumed complete) and a **Banach** space `Y` (`[CompleteSpace Y]`) over `𝕜` (`[RCLike 𝕜]`), a continuous linear operator `T : X →L[𝕜] Y` is compact if and only if its Banach adjoint `T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X` is compact.
   - The forward direction (`private lemma isCompactOperator_precomp_of_isCompactOperator_rclike`) requires neither `X` nor `Y` to be complete (matching Friedman's remark on p. 189), using total boundedness on a finite `ε / 4`-net into `s → 𝕜` and completeness of `StrongDual 𝕜 X`. The converse applies the forward direction to `T*` and pulls total boundedness back along the isometric embedding `NormedSpace.inclusionInDoubleDualLi 𝕜` into `Y**`, using `[CompleteSpace Y]`.

3. **Friedman, Theorem 5.2.4 (printed p. 190) — `range_smul_id_sub_eq_orthogonalBilin_ker` (proposed note `Fredholm-Solvability-Annihilators`):**
   - For a Banach space `X` over `𝕜` (`[RCLike 𝕜]`), a compact operator `T : X →L[𝕜] X`, and a nonzero scalar `μ : 𝕜` (`μ ≠ 0`), both Fredholm solvability identities hold:
     - (a) `(μ • ContinuousLinearMap.id 𝕜 X - T).range = ((μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - T.precomp 𝕜).ker).orthogonalBilin (topDualPairing 𝕜 X)`,
     - (b) `(μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - T.precomp 𝕜).range = ((μ • ContinuousLinearMap.id 𝕜 X - T).ker).orthogonalBilin (topDualPairing 𝕜 X).flip`.
   - Proved by rescaling `μI - T = μ • (I - μ⁻¹ • T)`, establishing closed range of `I - μ⁻¹ • T` via `Submodule.ClosedComplemented.of_finiteDimensional` and `ContinuousLinearMap.isStrictMap_isClosed_range_iff_restrict`, proving `(M^⊥)^⊥ = M` for closed `M ≤ X` via `exists_dual_vector 𝕜` on the normed quotient `X ⧸ M`, and proving `(A.precomp 𝕜).range = A.ker^⊥` for closed-range operators via Banach's bounded-preimage lemma (`exists_preimage_norm_le`) and `exists_extension_norm_eq`.

4. **Friedman, Theorem 5.2.9 (printed p. 192; eq. (5.2.3), p. 193) — `finiteDimensional_and_finrank_ker_smul_id_sub_eq` (proposed note `Fredholm-Equal-Nullity`):**
   - For a Banach space `X` over `𝕜` (`[RCLike 𝕜]`), a compact operator `T : X →L[𝕜] X`, and `μ ≠ 0`, both `(μ • id - T).ker` and `(μ • id - T.precomp 𝕜).ker` are `FiniteDimensional 𝕜` and have equal `Module.finrank 𝕜`.
   - Proved by rescaling to `I - μ⁻¹ • T`, identifying `Module.finrank 𝕜 (X ⧸ (I - T₀).range)` with `Module.finrank 𝕜 (I - T₀*).ker` via Theorem 5.2.4(a), and using continuity of the Fredholm index (`ContinuousLinearMap.index_continuousOn_isFredholm`) along the `ℝ`-homotopy `t ↦ I - (t : 𝕜) • T₀`.

## What Mathlib and the Library Already Had (and Overlap Analysis)

- **Mathlib (`.lake/packages/mathlib`):**
  - `Mathlib.Analysis.Normed.Operator.Compact.Basic` and `FiniteDimension`: `IsCompactOperator`, `IsCompactOperator.image_subset_compact_of_bounded`, `isCompactOperator_iff_isCompact_closure_image_closedBall`, `FiniteDimensional.of_isCompactOperator_id`.
  - `Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative`: `antilipschitz_of_not_hasEigenvalue`, `hasEigenvalue_or_mem_resolventSet`, and `hasEigenvalue_iff_mem_spectrum` (note: several declaration names guessed in `Friedman1982-classified.csv` lines 182–186 such as `isClosed_range_smul_id_sub` and `bijective_smul_id_sub_iff_injective` do not actually exist in Mathlib at this pin).
  - `Mathlib.Analysis.Normed.Operator.Fredholm.Basic` and `Open`: `ContinuousLinearMap.IsFredholm` and `ContinuousLinearMap.index_continuousOn_isFredholm` over `[NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]`.
  - Mathlib did **not** contain Theorem 5.1.1 (weak-to-norm sequential continuity), Theorem 5.1.4 (Schauder's theorem on the adjoint), Theorem 5.2.4 (primal and dual Fredholm annihilator range characterizations), or Theorem 5.2.9 (equality of primal and dual nullities for compact perturbations).

- **Existing `lean/AnalysisBase/FunctionalAnalysis/` modules:**
  - **Theorem 5.1.1:** Not present anywhere in `lean/` (`WeakConvergence.lean` covers boundedness and norm lower semicontinuity of weakly convergent sequences over `ℝ`, not compact operators).
  - **Theorem 5.1.4 vs `CompactOperators.schauder_compact_adjoint` (`CompactOperators.lean:137`):** `schauder_compact_adjoint` proves the special case `𝕜 = ℝ` under `[CompleteSpace E]` and `[CompleteSpace F]`. Friedman's Theorem 5.1.4 drops `[CompleteSpace X]` (`X` is an arbitrary normed space, which is sharp for the `↔` equivalence and explicitly used by Friedman on p. 189) and holds over `[RCLike 𝕜]` (`ℝ` or `ℂ`).
  - **Theorem 5.2.4 vs `CompactOperators.fredholm_alternative` (`CompactOperators.lean:404`) and `ClosedRange.closed_range_theorem` (`ClosedRange.lean:470`):** `fredholm_alternative` includes part (a) (`range(I - T) = ker(I - T*)^⊥`) only for `μ = 1` and `𝕜 = ℝ`, and **omits part (b)** (`range(μI - T*) = ker(μI - T)^⊥`) altogether (even for `μ = 1` over `ℝ`), as well as `μ ≠ 0` and `𝕜 = ℂ`.
  - **Theorem 5.2.9 vs `CompactOperators.fredholm_alternative` (`CompactOperators.lean:404`):** `fredholm_alternative` proves `FiniteDimensional ℝ (id - T).ker` and `Module.finrank ℝ (id - T).ker = Module.finrank ℝ (id - T*).ker` for `μ = 1` over `ℝ`, but omits `FiniteDimensional ℝ (id - T*).ker` from its public theorem signature (because `Module.finrank` is `0` on infinite-dimensional spaces, `0 = finrank (id - T*).ker` alone does not rule out an infinite-dimensional dual kernel when `ker(I - T) = ⊥`), and does not cover `μ ≠ 0` or `[RCLike 𝕜]`.
  - `CompactOperatorBasics.lean` (limits of finite-rank operators and Riesz's ball theorem) and `SpectralCompact.lean` (self-adjoint Rayleigh bounds, eigenbasis, Hilbert–Schmidt operators) had no overlap with these four results.

## What Is Left

Nothing from `TASK.md` was left unproved or omitted.

## New Definitions Needing Owner Approval

None. All four theorems are stated purely in terms of existing Mathlib definitions (`RCLike`, `IsCompactOperator`, `StrongDual`, `ContinuousLinearMap.precomp`, `ContinuousLinearMap.id`, `ContinuousLinearMap.ker`, `ContinuousLinearMap.range`, `Submodule.orthogonalBilin`, `topDualPairing`, `FiniteDimensional`, `Module.finrank`, `Filter.Tendsto`).

## Uncertainties / Notes for the Owner

- **Coordination with `docs/proposals/FA-COMPACT-OPERATORS.md`:** `FA-COMPACT-OPERATORS.md` has not yet been turned into `vault/` notes. Under Section 14 of `plan.md` ("Several sources: When a result exists in several sources, ported or ours, the most general version within the conventions of this section prevails"), when creating vault notes and challenges the owner may wish either to let `isCompactOperator_iff_isCompactOperator_precomp` (normed `X`, `[RCLike 𝕜]`) serve as the canonical `Schauder-Compact-Adjoint` result instead of creating two separate Schauder notes, or to keep `CompactOperators.lean` for the real `I - T` Brezis bundle and `CompactComplements.lean` for the `[RCLike 𝕜]` / normed-domain / dual-range / `μ ≠ 0` complements.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.CompactComplements check_axioms`: passed with zero warnings on `CompactComplements.lean` (beyond the standard `imports Mathlib` notice).
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.CompactComplements`: `check_axioms: OK (47 declarations)`.
- `python3 tools/mfg.py check`:
  - `check_replay: OK (6884 declarations in 273 modules)`
  - `check_axioms: OK (6884 declarations)`
  - `coherence: 430 notes, 0 problems`
