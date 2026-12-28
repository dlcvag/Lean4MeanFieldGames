# Report: ET-SLATER-MULTIPLIERS

## Summary

Formalized the cone-program Lagrangian computation, saddle-point characterization, strong duality under Slater's condition without coercivity, and Theorem III.5.1 from I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter III, Section 5 (pp. 63–68), in `lean/AnalysisBase/Convex/SlaterMultipliers.lean`:

- **`AnalysisBase.Convex.cone_lagrangian_eq`** (`(5.28)`, p. 67): computes the exact value of `lagrangian Φ u p*` for the cone-program perturbation function `Φ(u, p) = if u ∈ A ∧ p - B u ∈ K then (J u : EReal) else ⊤` for all `(u, p*)`: `⊤` when `u ∉ A`, `((J u - p* (B u) : ℝ) : EReal)` when `u ∈ A` and `-p* ∈ K*`, and `⊥` when `u ∈ A` and `-p* ∉ K*`. This agrees everywhere with `(5.28)` under footnote `(1)` on p. 67 (`(+∞) ∸ (+∞) = +∞`), avoiding the `⊤ - ⊤ = ⊥` discrepancy of literal `EReal` subtraction when `u ∉ A` and `-p* ∉ K*`.
- **`AnalysisBase.Convex.cone_isSaddlePointOn_lagrangian_iff`** (`(5.29)`–`(5.31)`, p. 67): for nonempty `A`, characterizes global saddle points `(u_bar, pstar_bar)` of `lagrangian Φ` on `V × StrongDual ℝ Y` as `u_bar ∈ A`, `-pstar_bar ∈ K*`, and `J u_bar - p* (B u_bar) ≤ J u_bar - pstar_bar (B u_bar) ≤ J u - pstar_bar (B u)` for all `u ∈ A` and `-p* ∈ K*`.
- **`AnalysisBase.Convex.cone_zero_gap_and_dual_attainment_of_slater`** (Proposition III.5.2 stability part, p. 66): under convexity of `A`, `J`, cone-convexity `(5.11)` of `B`, Slater's condition `(5.24)`, and finite primal infimum, without reflexivity or coercivity, proves dual attainment in `(5.23)` and zero duality gap.
- **`AnalysisBase.Convex.cone_primal_optimal_iff_exists_multiplier`** (Theorem III.5.1 and `(5.32)`, p. 68): under the same hypotheses together with closedness of `K` (for bipolarity `(5.9)` in the converse direction), characterizes primal optimality of `u_bar ∈ A` in `(5.14)` by existence of a multiplier `pstar_bar` with `-pstar_bar ∈ K*` satisfying `(5.30)`, and proves complementary slackness `pstar_bar (B u_bar) = 0` `(5.32)` for every such multiplier.

## Reuse of Existing Library & Book Notes

- Reused `AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater` (`lean/AnalysisBase/Convex/ConeConstraints.lean`), `AnalysisBase.Convex.lagrangian` (`lean/AnalysisBase/Convex/Lagrangian.lean`), and Mathlib's `PointedCone.dual`, `ProperCone.hyperplane_separation_point`, and `IsSaddlePointOn`.
- Checked pp. 63–64 for `(5.10)`–`(5.13)` and pp. 66–68 for `(5.23)`–`(5.32)`. Noted minor printed typos on p. 68 (`p̄* ∈ Y` for `p̄* ∈ Y*`, `∀ û ∈ 𝒜` for `∀ u ∈ 𝒜`).
- Statement proposals and design notes are recorded in `docs/proposals/ET-SLATER-MULTIPLIERS.md`.
- **New definitions:** none.
- **Unfinished items:** none.

## Verification

- `lake build AnalysisBase.Convex.SlaterMultipliers check_axioms`: succeeded (0 errors, 0 lint warnings).
- `lake exe check_axioms AnalysisBase.Convex.SlaterMultipliers`: `check_axioms: OK (159 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11354 declarations in 472 modules)`, `check_axioms: OK (10515 declarations)`, both book PDFs built, `coherence: 549 notes, 0 problems`).
