# Report: GT-CLASSICAL-MAXIMUM

## Summary

Formalized the classical weak maximum principle, comparison principle, uniqueness, and a priori supremum bounds for second-order elliptic operators in non-divergence form from Gilbarg and Trudinger (*Elliptic Partial Differential Equations of Second Order*, Springer, 2001), Chapter 3, §§3.1 and 3.3:

- **Theorem 3.1 (Weak Maximum Principle, p. 32)** — `lean/PDEBase/Elliptic/ClassicalMaximumPrinciple.lean`:
  - `PDEBase.gt_weak_maximum_principle` (`c = 0`, `L u ≥ 0`, bounded open `U`, `u ∈ C^2(U) ∩ C^0(closure U)` → `sSup (u '' U) ≤ sSup (u '' frontier U)`).
  - `PDEBase.gt_weak_minimum_principle` (dual for `L u ≤ 0`).
- **Corollary 3.2 (p. 33)** — `lean/PDEBase/Elliptic/ClassicalMaximumPrinciple.lean`:
  - `PDEBase.gt_weak_maximum_principle_nonpos_zeroth_order` (`c ≤ 0`, `L u ≥ 0` → `sSup (u '' U) ≤ sSup ((fun y => max (u y) 0) '' frontier U)`).
  - `PDEBase.gt_weak_minimum_principle_nonpos_zeroth_order` (dual for `c ≤ 0`, `L u ≤ 0`).
  - `PDEBase.gt_sup_abs_eq_frontier` (`c = 0`, `L u = 0` → `sSup ((fun x => |u x|) '' U) ≤ sSup ((fun y => |u y|) '' frontier U)`).
- **Theorem 3.3 (Comparison Principle & Uniqueness, p. 33)** — `lean/PDEBase/Elliptic/ClassicalMaximumPrinciple.lean`:
  - `PDEBase.gt_comparison_principle` (`c ≤ 0`, `L u ≥ L v` on `U`, `u ≤ v` on `frontier U` → `u ≤ v` on `U`).
  - `PDEBase.gt_dirichlet_uniqueness` (`c ≤ 0`, `L u = L v` on `U`, `u = v` on `frontier U` → `u = v` on `U`).
- **Theorem 3.7 (Global A Priori Bound, p. 36)** — `lean/PDEBase/Elliptic/ClassicalAprioriBounds.lean`:
  - `PDEBase.gt_apriori_bound_slab` (slab width `d` along unit direction `ν`, `L u ≥ f`, `c ≤ 0`, constant `C = Real.exp ((β + 1) * d) - 1`).
  - `PDEBase.gt_apriori_bound_eq_slab` (two-sided `|u|` bound for `L u = f` on a slab of width `d`).
  - `PDEBase.gt_apriori_bound` and `PDEBase.gt_apriori_bound_eq` (specializations to `d = Metric.diam U`).
- **Corollary 3.8 (General `c` on Narrow Slabs, p. 37)** — `lean/PDEBase/Elliptic/ClassicalAprioriBounds.lean`:
  - `PDEBase.gt_apriori_bound_general_c_slab` (removes `c ≤ 0` when `C * sSup ((fun x => max (c x) 0 / lam x) '' U) < 1`).
  - `PDEBase.gt_apriori_bound_general_c` (specialization to `d = Metric.diam U`).

## Reuse of Existing Library & Design Notes

- No new definitions were introduced. The operator is written directly in Gilbarg–Trudinger's sign convention `+∑ a x i j D_{ij} u + ∑ b x i D_i u + c x * u x` using `fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)`, matching the style of `lean/PDEBase/SecondOrderTest.lean`.
- `PDEBase.spatial_operator_nonneg_of_isLocalMax` (from `lean/PDEBase/SecondOrderTest.lean`) was reused for the interior maximum test in `ClassicalMaximumPrinciple.lean`.
- `lean/PDEBase/WeakMaximumPrinciple.lean` already contained the opposite-sign `-trace(A D²u) + b·Du + c u` weak maximum principle for a fixed `a, b, c`; the new modules generalize to spatially varying `a, b, c` in Gilbarg–Trudinger's sign convention with full Theorem 3.1, Corollary 3.2, Theorem 3.3, Theorem 3.7, and Corollary 3.8.
- Statement proposals and design notes are recorded in `docs/proposals/GT-CLASSICAL-MAXIMUM.md`.

## Verification

- `lake build PDEBase.Elliptic.ClassicalMaximumPrinciple PDEBase.Elliptic.ClassicalAprioriBounds check_axioms`: succeeded (0 errors, 0 lint warnings).
- `lake exe check_axioms PDEBase.Elliptic.ClassicalMaximumPrinciple PDEBase.Elliptic.ClassicalAprioriBounds`: `check_axioms: OK (41 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11379 declarations in 473 modules)`, `check_axioms: OK (10540 declarations)`, both book PDFs built, `coherence: 549 notes, 0 problems`).
