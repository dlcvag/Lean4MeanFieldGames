# Report for Task `CONVEX-EKELAND`

## 1. What Was Done

1. **Searched Mathlib (`v4.35.0`) and `lean/AnalysisBase/`:**
   - Searched `.lake/packages/mathlib/Mathlib/` (including `Mathlib/Topology/MetricSpace/` and `Mathlib/Topology/EMetricSpace/`) for `ekeland` and `caristi`. Confirmed that Mathlib at the pinned revision (`56a005855ea17e0b0958f73ec801ae140b0a1679`) does **not** yet have Ekeland's variational principle or Caristi's fixed point theorem.
2. **Checked Ekeland and Témam (1999) (`Ekeland`, Chapter I, Section 6, printed pp. 28–33, PDF pp. 43–48):**
   - Verified the statements and numbering of Proposition I.6.1 (p. 29), Theorem I.6.1 (pp. 29–30, eq. (6.8)–(6.10)), eq. (6.11)–(6.13) (p. 30), and Corollary I.6.1 (p. 30, eq. (6.14)–(6.17)), as well as the Gâteaux differentiability characterization in Chapter I, Section 5.2, eq. (5.11) (p. 23).
3. **Wrote `docs/proposals/CONVEX-EKELAND.md`:**
   - Documented the three proposed results (`Ekeland-Variational-Principle`, `Caristi-Fixed-Point`, and `Almost-Critical-Minimizing-Sequence`), their readable mathematical statements, exact source citations in `Ekeland` (plus proposed BibTeX entries for Ekeland 1974 and Caristi 1976 since `bibliography/proposed.bib` is outside this packet's `allowed_paths`), and their exact Lean 4 signatures in `namespace AnalysisBase.Convex`.
4. **Proved all three results in `lean/AnalysisBase/Convex/Ekeland.lean` (with zero `sorry`s):**
   - `AnalysisBase.Convex.ekeland_variational_principle_real`: Real-valued Ekeland variational principle on any complete metric space `X`, proved by constructing a sequence `x n` in the nested closed Ekeland cones `{z | φ z + ε * dist (x n) z ≤ φ (x n)}` whose objective values approach the cone infimum within `1 / (n + 1)`.
   - `AnalysisBase.Convex.ekeland_variational_principle` (`Ekeland-Variational-Principle`): Extended-real (`EReal`) Ekeland variational principle for proper lower semicontinuous functions bounded below on a complete metric space, deduced by restricting `f` to its closed sublevel set `{x | f x ≤ f u}` (where `f` is finite and real-valued).
   - `AnalysisBase.Convex.caristi_fixed_point` (`Caristi-Fixed-Point`): Caristi's fixed point theorem on a complete nonempty metric space, deduced as a 6-line consequence of `ekeland_variational_principle_real`.
   - `AnalysisBase.Convex.almost_critical_minimizing_sequence` (`Almost-Critical-Minimizing-Sequence`): Existence of a minimizing sequence `u : ℕ → E` with `f (u n) → sInf (Set.range f)` and `‖f' (u n)‖ → 0` for any lower semicontinuous Gâteaux-differentiable function bounded below on a Banach space `E`.
5. **Verified Build and Checks:**
   - Ran `lake build AnalysisBase.Convex.Ekeland check_axioms`, `lake exe check_axioms AnalysisBase.Convex.Ekeland`, and `python3 tools/mfg.py check`. All passed with zero errors, zero `sorry`s, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 2. Surprises and Notes for the Owner

1. **Mathlib `v4.35.0` Does Not Have Ekeland's Variational Principle:**
   - Although `TASK.md` noted that Mathlib might have Ekeland's principle in `Mathlib/Topology/MetricSpace/` or `Mathlib/Topology/EMetricSpace/`, searching the pinned Mathlib tree confirmed it is not present in `v4.35.0`. Proving it directly via the nested closed sublevel cones `ekelandCone` took ~140 lines of elementary metric space and real analysis and is a strong candidate for upstreaming to Mathlib (`UPSTREAM-CANDIDATES`).
2. **Explicit Hypotheses in `Caristi-Fixed-Point` and `Almost-Critical-Minimizing-Sequence`:**
   - In `caristi_fixed_point`, `[Nonempty X]` is included explicitly so the statement is not false on `Empty`, and `φ : X → ℝ` is real-valued so `φ x - φ (T x)` avoids `∞ - ∞`.
   - In `almost_critical_minimizing_sequence`, `(hlsc : LowerSemicontinuous f)` is included explicitly, matching Ekeland and Témam's Corollary I.6.1 (printed p. 30: "Let $F$ be a Gâteaux-differentiable l.s.c. function of $V$ into $\mathbb{R}$"), because Gâteaux differentiability alone does not imply lower semicontinuity on a Banach space.
3. **Proposed Bibliography Entries:**
   - `Ekeland` (Ekeland and Témam, 1999) is already in `bibliography/mfgv10_nn.bib` and is cited for all results. Because `bibliography/proposed.bib` is not in `packet.toml`'s `allowed_paths`, the BibTeX entries for `ekelandVariationalPrinciple1974` and `caristiFixedPoint1976` are included in `docs/proposals/CONVEX-EKELAND.md` for addition on `main`.
