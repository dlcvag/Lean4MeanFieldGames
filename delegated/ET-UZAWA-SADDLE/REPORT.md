# Report: ET-UZAWA-SADDLE

## Summary

Formalized Lemma VII.1.2 (p. 188) and the unconditional Proposition VII.1.1 (p. 189) from I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter VII, Section 1.1, in `lean/AnalysisBase/Convex/UzawaSaddle.lean`:

- **`AnalysisBase.Convex.uzawa_exists_saddlePoint`** (Lemma VII.1.2, p. 188): under hypotheses `(1.1)`, `(1.2)`, and `(1.4)`–`(1.9)` (real Hilbert spaces `V`, `Z`; nonempty closed convex `A ⊆ V`, `B ⊆ Z` with `B` bounded; `J` Gâteaux differentiable with `α`-strongly monotone derivative on `A`; `v ↦ ⟪p, Φ v⟫` convex and lower semicontinuous on `A` for each `p ∈ B`; `Φ` `c`-Lipschitz on `A`), `L(u, p) = J u + ⟪p, Φ u⟫` admits at least one saddle point `(u_bar, p_bar)` on `A × B`, its first component `u_bar` is uniquely determined, and `u_bar` solves the primal minimax problem `(1.3)` `inf_{u ∈ A} sup_{p ∈ B} L(u, p)` (expressed in `EReal`).
- **`AnalysisBase.Convex.uzawa_tendsto_unconditional`** (Proposition VII.1.1, p. 189, unconditional): under the same hypotheses, removes the saddle-point hypothesis from `AnalysisBase.Convex.uzawa_tendsto` using Lemma VII.1.2, showing that any Uzawa iterate sequences `u : ℕ → V`, `p : ℕ → Z` satisfying `(1.19)`–`(1.21)` with `0 < ρ_min ≤ ρ n ≤ ρ_max` and `c ^ 2 * ρ_max < 2 * α` converge strongly `u n → u_bar` to the unique saddle-point primal component / solution of `(1.3)`.
- **`AnalysisBase.Convex.exists_uzawa_iterates_tendsto`** (Proposition VII.1.1, p. 189, with iterate construction): under the same hypotheses, for any starting point `p₀ ∈ B`, constructs sequences `u : ℕ → V` in `A` and `p : ℕ → Z` in `B` with `p 0 = p₀` satisfying `(1.19)`–`(1.21)` (using `exists_minimizer_of_reflexive` for each primal step `(1.20)` and Mathlib's `exists_norm_eq_iInf_of_complete_convex` for each dual projection `(1.21)`), and proves `u n → u_bar`.

## Reuse of Existing Library & Book Corrections

- Reused `AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv` and `AnalysisBase.Convex.uzawa_tendsto` (`lean/AnalysisBase/Convex/Uzawa.lean`), `AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive` (`lean/AnalysisBase/Convex/MinimaxCoercive.lean`), `AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn` (`lean/AnalysisBase/Convex/SaddlePoints.lean`), `AnalysisBase.Convex.exists_minimizer_of_reflexive` (`lean/AnalysisBase/Convex/EkelandTemamBasics.lean`), `AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive` (`lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean`), and Mathlib's `IsSaddlePointOn` and `exists_norm_eq_iInf_of_complete_convex`.
- Applied the two printed-book corrections noted in `Uzawa.lean` and `docs/proposals/ET-UZAWA-SADDLE.md`: `‖Φ u - Φ v‖ ≤ c * ‖u - v‖` in `(1.9)` (instead of `‖u - v‖²`) and `c ^ 2 * ρ_max < 2 * α` in `(1.23)`.
- Confirmed against printed p. 188 that Lemma VII.1.2 assumes boundedness of `B` `(1.5)` rather than a cone/Slater condition (the inventory short name was inaccurate).
- **New definitions:** none.
- **Unfinished items:** none.

## Verification

- `lake build AnalysisBase.Convex.UzawaSaddle check_axioms`: succeeded (0 errors, 0 lint warnings).
- `lake exe check_axioms AnalysisBase.Convex.UzawaSaddle`: `check_axioms: OK (176 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11349 declarations in 472 modules)`, `check_axioms: OK (10510 declarations)`, both book PDFs built, `coherence: 549 notes, 0 problems`).
