# REFACTOR-SCOUT Report

## What I Did

1. **Verified clone isolation and read rules:** Confirmed `git branch --show-current` printed
   `work/REFACTOR-SCOUT` in `~/WorkLocal/lean4mfg/delegated/REFACTOR-SCOUT` and reviewed
   `AGENTS.md`, `delegated/REFACTOR-SCOUT/TASK.md`, and `plan.md` §§7, 11, 12.
2. **Surveyed both `main` snapshots and all active unlanded branches:**
   - Noticed that `work/REFACTOR-SCOUT`'s local branch base (`0677451`, Mathlib `56a005855ea1`) had
     48 `lean/` files (14,511 lines, 0 files over 1,000 lines), whereas live `main` (`8f922cbeff7b`,
     Mathlib `074063781836`) now has 120 `lean/` files (46,806 lines) + 23 paper-package files in
     `examples/FerreiraGomesUcer2025/lean/` (5,960 lines), alongside 59 unlanded `lean/` files across
     the 38 active `work/*` branches reported by `python3 tools/mfg.py watch`.
   - Scanned all 202 `.lean` files across live `main`, `examples/`, and the 38 unlanded `work/*`
     branches (3,301 declarations, including 1,694 `private` declarations), tagging each finding
     explicitly with `[main]` or `[work/<ID>]` and noting which items were already present at
     `0677451`.
3. **Verified every Mathlib replacement against `.lake/packages/mathlib`:**
   - Checked `.lake/packages/mathlib/Mathlib` via `git grep` and direct file reads against **both**
     Mathlib pins (`074063781836` and `56a005855ea1`) to ensure every cited Mathlib lemma actually
     exists at the pinned version and to avoid false positives (for example, confirming that
     Carleson's `HasWeakType` / `globalMaximalFunction` are *not* in the pinned Mathlib, whereas
     `Complex.norm_le_interp_of_mem_verticalClosedStrip₀₁'`,
     `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`,
     `MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported`,
     `MeasureTheory.Measure.eqOn_Icc_of_ae_eq`,
     `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`,
     `ContinuousLinearMap.opNorm_le_of_unit_norm`, and `Matrix.toEuclideanCLM` are).
4. **Wrote `docs/REFACTOR_CANDIDATES.md`:**
   - **§1 (Lemmas proved more than once):** 16 clusters (~2,850 net lines saved in `lean/`, plus
     ~240 lines in `examples/FerreiraGomesUcer2025`).
   - **§2 (Private helpers duplicating pinned Mathlib):** 12 items (~390 net lines saved).
   - **§3 (Files over 1,000 lines):** Concrete deduplication and module-split plans for all 13 files
     over 1,000 lines (7 on `main` up to 1,992 lines + 6 on unlanded `work/*` branches up to 1,172
     lines), plus a 10-file watch list at 967–999 lines.
   - **§4 (Proofs substantially shortened by current Mathlib lemmas):** 9 items (~685 additional
     non-overlapping lines saved).
   - **Total estimated net saving in `lean/`:** ~3,925 lines, while bringing all 13 oversized files
     comfortably under 1,000 lines.

## What I Am Unsure Of

- **Exact line counts after import/docstring headers:** When splitting large modules (e.g.
  `SobolevInequalities.lean` at 1,992 lines or `Coarea.lean` at 1,750 lines) or extracting shared
  helper modules (`IntervalBase.lean`, `PDEBase/Common/HessianMaximum.lean`), each new file adds
  ~25–35 lines of copyright header, imports, and module docstring. The net line-saving estimates in
  `docs/REFACTOR_CANDIDATES.md` deduct ~30 lines per proposed new file, but exact totals may vary by
  ±15–25 lines per item once formatted to 100 columns.
- **Landing order of unlanded `Interval*`, `LP-*`, and `FA-*` branches:** Several unlanded branches
  developed in parallel (`INTERVAL-EXTENSION-DENSITY`, `INTERVAL-SOBOLEV-EMBEDDING`,
  `INTERVAL-SOBOLEV-CHARACTERIZATIONS`, `INTERVAL-SOBOLEV-CALCULUS`, `INTERVAL-CHAIN-PRODUCTS`,
  `INTERVAL-DIRICHLET`, `BV-SECTIONAL-BRIDGE`; and `FA-ANNIHILATORS`, `FA-CLOSED-RANGE`,
  `FA-COMPACT-OPERATORS`) carry private copies specifically so they could compile independently
  before sibling branches landed. Deduplicating them in the refactoring pass assumes those branches
  have landed first.

## What Surprised Me

1. **Deduplication alone resolves 8 of the 13 files over 1,000 lines without splitting:**
   `SobolevLines.lean` (1,056 → ~917), `Convex/Calculus.lean` (1,003 → ~709),
   `IntervalExtension.lean` (1,172 → ~800), `SectionalBridge.lean` (1,125 → ~995),
   `IntervalEmbedding.lean` (1,109 → ~874), `IntervalCharacterizations.lean` (1,007 → ~767), and
   `BitingYoung.lean` (1,001 → ~886) all drop below 1,000 lines purely by removing duplicated
   private helpers (and `WeakApproximation.lean` drops from 999 to ~654 lines).
2. **Seven-way duplication of 1D Du Bois-Reymond (`w' = 0 ⇒ const` a.e.) and five-way duplication
   of Friedrichs mollifier `L^p` convergence:** Because 1D Sobolev, BV sectional bridge, elliptic 1D
   Dirichlet, BV coarea, and `Lp` mollification batches were dispatched in parallel, the 1D
   test-primitive / constant-characterization tower was written 7 times (~1,035 lines across `main`
   and unlanded branches) and `‖ρ_ε ⋆ f - f‖_{L^p} → 0` was proved 5 times (~940 lines).
3. **Public theorems re-proved privately in downstream files:** Several files re-prove privately
   lemmas that are already *public* in earlier modules on `main` — notably
   `CylinderRellich.lean:239–326` re-proving `CylinderPoincare.ae_integral_smoothPeriodic_of_hasWeakSpaceDeriv`
   and `ae_hasWeakDeriv_of_hasWeakSpaceDeriv` (88 lines), `SobolevLines.lean:545` re-proving
   `Cylinder.ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero` (24 lines), `Coarea.lean:523`
   re-proving `VariationDensity.variation_le_lintegral_fderiv_norm`, and `[work/LP-CONVERGENCE-THEOREMS]`
   `ConvergenceTheorems.lean:143–188` re-proving `DominatedSubsequence.exists_subseq_ae_tendsto_dominated`
   with an identical signature (65 lines).
