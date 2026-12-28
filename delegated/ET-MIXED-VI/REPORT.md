# Report: ET-MIXED-VI

## Summary

Implemented Lemmas II.3.1, II.3.2, II.3.3 and Theorem II.3.1 of I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM Classics in Applied Mathematics, 1999), Chapter II, Section 3, pp. 41–44:

- **`lean/AnalysisBase/Monotone/MixedVIFiniteDimension.lean`**
  - `AnalysisBase.Monotone.exists_mixed_vi_of_finiteDimensional_bounded` — **Lemma II.3.1 (p. 41)**: existence of a solution `u ∈ V` (`φ u < ⊤`) to `φ u ≤ φ v + ⟨A u - f, v - u⟩` in a finite-dimensional real normed space when `dom φ = {v | φ v < ⊤}` is bounded, proved by transporting to `EuclideanSpace ℝ (Fin (finrank ℝ V))`, constructing Moreau's proximity map via `AnalysisBase.Convex.exists_minimizer_of_reflexive` and `isMinOn_add_iff_mixed_variational_inequality`, proving nonexpansiveness `(3.10)`–`(3.11)`, and applying Brouwer's fixed-point theorem (`AnalysisBase.FixedPoints.schauder_fixed_point`).
  - `AnalysisBase.Monotone.exists_mixed_vi_of_finiteDimensional` — **Lemma II.3.2 (p. 42)**: existence in a finite-dimensional real normed space under the coercivity condition `(3.5)`, proved by truncating `φ` to closed balls `closedBall 0 r_k` (`r_k → ∞`), applying Lemma II.3.1, bounding `‖u_k‖` via coercivity, and extracting a convergent subsequence.
- **`lean/AnalysisBase/Monotone/MixedVariationalInequality.lean`**
  - `AnalysisBase.Monotone.minty_liminf_le_of_weakly_tendsto` — **Lemma II.3.3 (p. 43)**: Minty–Brezis pseudomonotonicity lemma for an arbitrary `[l.NeBot]` filter on an arbitrary index type `ι`, using `EReal` `limsup`/`liminf`.
  - `AnalysisBase.Monotone.exists_mixed_vi_of_reflexive` — **Theorem II.3.1 (p. 41)**: existence for monotone mixed variational inequalities in a reflexive real Banach space `V`, proved by solving on each finite-dimensional subspace `W` containing `v₀` via Lemma II.3.2, extracting a weak cluster point along an ultrafilter finer than the directed family of subspaces via Banach–Alaoglu (`WeakDual.isCompact_closedBall`), proving weak lower semicontinuity of `φ` along arbitrary filters via `Convex.toWeakSpace_closure`, and applying Lemma II.3.3.
- **`docs/proposals/ET-MIXED-VI.md`** — full proposal with note names, readable statements, and exact Lean signatures matching the implementation.

## Design Notes & Differences from the Book

1. **No new public definitions** were needed: all statements use existing `AnalysisBase.Convex.IsProper`, `AnalysisBase.Monotone.IsMonotoneOperator`, and Mathlib definitions.
2. **Lemma II.3.1 hypotheses and `dom φ` closedness:** As seen in the book's proof (pp. 41–42), neither monotonicity `(3.4)` nor coercivity `(3.5)` is needed when `V` is finite-dimensional and `dom φ` is bounded, so they are omitted from `exists_mixed_vi_of_finiteDimensional_bounded`. Furthermore, since a proper convex l.s.c. function with bounded domain need not have a closed effective domain (e.g., `1 / (1 - x²)` on `(-1, 1)`), Brouwer's theorem (`schauder_fixed_point`) is applied to a closed ball `closedBall 0 (max R₀ 0)` containing `dom φ` rather than to `dom φ` itself.
3. **Weak lower semicontinuity & `φ u < ⊤` in Theorem II.3.1:** `le_liminf_of_weakly_tendsto_filter` extends weak lower semicontinuity of proper convex l.s.c. functions from sequences (`AnalysisBase.FunctionalAnalysis.le_liminf_of_weakly_tendsto_of_convexOn`) to arbitrary `NeBot` filters using `Convex.toWeakSpace_closure`. In Theorem II.3.1, finiteness `φ u < ⊤` is explicitly proved via monotonicity at `(u_net W, v₀)` before evaluating `(3.15)` at `v = u`.
4. **`EReal` `limsup`/`liminf`:** Used in Lemma II.3.3 and Theorem II.3.1 to avoid `ℝ`-valued `IsBoundedUnder` junk values.

## Verification

All checks passed with zero `sorry`, zero custom axioms, and zero linter warnings:

- `lake build AnalysisBase.Monotone.MixedVIFiniteDimension AnalysisBase.Monotone.MixedVariationalInequality check_axioms`: `Build completed successfully (9061 jobs).`
- `lake exe check_axioms AnalysisBase.Monotone.MixedVIFiniteDimension AnalysisBase.Monotone.MixedVariationalInequality`: `check_axioms: OK (214 declarations)`
- `python3 tools/mfg.py check`: `check_replay: OK (11381 declarations in 473 modules)`, `check_axioms: OK (10542 declarations)`, `coherence: 549 notes, 0 problems` (exit code 0).
