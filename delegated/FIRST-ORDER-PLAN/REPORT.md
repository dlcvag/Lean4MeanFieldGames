# Report: `FIRST-ORDER-PLAN`

## Summary of Work

1. **Surveyed Paper Analyses, Source TeX, and Existing Codebase**:
   - Inspected `paper_registry/ROADMAP.md`, `book/structure.toml`, `book.md`, `paper_registry/GomesUcer2026.toml`, `paper_registry/GomesRicciardi2026.toml`, `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`, `paper_registry/analysis/GomesUcer2026-graph.md`, `paper_registry/analysis/GomesRicciardi2026-graph.md`, `docs/BV_PLAN.md`, and `docs/CONVEX_DUALITY_PLAN.md`.
   - Checked exact line numbers and theorem statements in `literature/papers/GomesUcer2026/main.tex` and `literature/papers/GomesRicciardi2026/final_version.tex`.
   - Audited existing declarations in `lean/AnalysisBase/Sobolev/Cylinder*.lean`, `lean/AnalysisBase/Domains/Torus*.lean`, `lean/AnalysisBase/Convex/*.lean`, `lean/AnalysisBase/Monotone/*.lean`, `lean/AnalysisBase/Lp/*.lean`, and the read-only siblings `StationaryMFG` and `WeakStrongUniqueness`.

2. **Wrote `docs/FIRST_ORDER_MFG_PLAN.md`**:
   - **Section 1**: Separated what `GomesUcer2026` and `GomesRicciardi2026` need (with exact line citations to `main.tex` and `final_version.tex`) into reusable library components vs. paper-specific packages (`Papers/GomesUcer2026` and `Papers/GomesRicciardi2026`), and specified what the general first-order chapter (`MFG/FirstOrder` and interfaces) should state beyond both papers: Lagrangian flows and the continuity equation, weak solutions in the sense of Cardaliaguet and three-way equivalence with primal-dual minimizers and VI solutions, vanishing viscosity, and regularity of the density ($L^\beta$ flux regularity, translation-monotonicity Sobolev density bounds, and displacement convexity).
   - **Section 2**: Catalogued exact declarations available in `lean/`, Mathlib v4.35.0, planned upstream modules (`docs/BV_PLAN.md`, `docs/CONVEX_DUALITY_PLAN.md`), and read-only siblings (`StationaryMFG`, `WeakStrongUniqueness`).
   - **Section 3**: Provided exact Lean 4 `Spec/` definitions (explicitly flagged for owner approval) and first-group theorem statements on the periodic cylinder `ℝ × UnitAddTorus (Fin d)`, verified to compile with `sorry` using `lake env lean` (exit code 0) in a temporary scratch file outside the repository.
   - **Section 4**: Organized the library theory into 6 deliverable groups (3–6 results each, smallest useful first) mapped to `MFG/Systems`, `PDEBase/FokkerPlanck`, `MFG/Potential`, `MFG/FirstOrder`, `MFG/Weak`, and `MFG/Uniqueness` in `book/structure.toml`.
   - **Section 5**: Recorded neutral notes on four formalization subtleties in `GomesUcer2026` and `GomesRicciardi2026` (extended-real integrals in `def.weak.sol`, vacuum convention in `def:M`, intermediate typo in the proof of Corollary `cor:dual`, and measure pairing with the singular time derivative $u_t^{\text{s}}$).

## Verification

- Compiled all proposed `Spec/` definitions and 12 theorem statements in `/tmp/first_order_mfg_plan_scratch.lean` via `lake env lean /tmp/first_order_mfg_plan_scratch.lean` (exit code 0, only expected `declaration uses 'sorry'` warnings), and removed the scratch file afterwards.
- Confirmed `git status --short` shows only the allowed files (`docs/FIRST_ORDER_MFG_PLAN.md` and `delegated/FIRST-ORDER-PLAN/REPORT.md`).
