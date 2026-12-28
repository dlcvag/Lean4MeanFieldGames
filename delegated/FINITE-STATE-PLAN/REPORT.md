# Task Report: `FINITE-STATE-PLAN`

## Summary of Work

1. **Literature and Structural Survey (`GPV`, `gomesDiscreteTimeFinite2010`, `gomesContinuousTimeFinite2013`, `gomes2011`, `GF`)**:
   - Surveyed `literature/books/GomesPimentelVoskanyan2016.pdf` (`GPV`, SHA-256 `fdfa8cb3...`, Preface pp. 4–5, Chapter 1 §1.1.1–1.1.5 pp. 9–13, Theorem 1.1 p. 11, Proposition 1.2 p. 11, Eq. (1.18)–(1.24) pp. 12–13, Theorem 1.3 p. 13, Chapter 4 §4.1 Propositions 4.1 & 4.3 pp. 35–36, Chapter 6 §6.2 Propositions 6.3 & 6.6 pp. 62–64, §6.7 Proposition 6.14 p. 67, and Chapter 10 Theorems 10.1 & 10.2 pp. 91–94) and the finite-state bibliography entries (`gomesDiscreteTimeFinite2010`, `gomesContinuousTimeFinite2013`, `gomes2011`, `GF`).
   - Identified the exact finite-state counterparts of single-agent optimal control and verification, forward Kolmogorov / Markov evolution on the probability simplex, stationary ergodic and discounted MFG systems, Lasry–Lions duality uniqueness, potential finite-state MFGs and Hamiltonian energy conservation, and equilibrium existence.

2. **Mathlib v4.35.0 and `lean/` Inventory**:
   - Noted that `stdSimplex` in `Mathlib/Analysis/Convex/StdSimplex.lean` is deprecated in Mathlib v4.35.0 in favor of the `Finsupp`-based `Convexity.StdSimplex`, whereas `lean/AnalysisBase/Monotone/VariationalInequality.lean` already defines `simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ)` and proves `convex_simplex`, `single_mem_simplex`, `isCompact_simplex`, and `simplex_subset_convexHull`.
   - Identified that `AnalysisBase.Monotone.exists_weak_vi_convexHull` and `strong_vi_of_weak_vi` (`lean/AnalysisBase/Monotone/VariationalInequality.lean`) directly yield existence of monotone variational equilibria on `ProbSimplex ι` without requiring Brouwer's fixed-point theorem (which is not in Mathlib v4.35.0).
   - Cataloged all relevant declarations in `lean/AnalysisBase/Convex/`, `Mathlib/Analysis/ODE/PicardLindelof.lean`, `Mathlib/Analysis/ODE/Gronwall.lean`, `Mathlib/Analysis/ODE/ExistUnique.lean`, `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`, and `Mathlib/Topology/MetricSpace/Contracting.lean`.

3. **Compiled Lean 4 Statements and Deliverable Plan (`docs/FINITE_STATE_PLAN.md`)**:
   - Formulated 10 proposed `Spec/` definitions (explicitly flagged for owner approval) and 14 theorem statements across 5 deliverable groups (`MFG/FiniteState`, `MFG/Uniqueness`, `MFG/Potential`), and verified that all statements compile cleanly with `lake env lean` in a temporary scratch file outside the repository before removing the scratch file.
   - Documented neutral notes on source imprecisions and hidden hypotheses (state-difference gauge $\Delta_i u$ and support restriction in stationary ergodic uniqueness, strict convexity in difference variables, simplex boundary KKT inequalities vs. interior Euler–Lagrange equations, and backward ODE sign conventions).

## Verification

- Verified `git branch --show-current` is `work/FINITE-STATE-PLAN`.
- Verified all proposed Lean 4 definitions and theorem statements in `docs/FINITE_STATE_PLAN.md` compile with `lake env lean` (exit code 0).
- Verified `git status --short` shows only `docs/FINITE_STATE_PLAN.md` and `delegated/FINITE-STATE-PLAN/REPORT.md`.
