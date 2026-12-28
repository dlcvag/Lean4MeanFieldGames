# Report: ABGU-RECTANGLE-PARTS

Branch: `work/ABGU-RECTANGLE-PARTS`
Date: 20 November 2026

## Summary

All five items from `TASK.md` were stated in `docs/proposals/ABGU-RECTANGLE-PARTS.md` and proved in
full without `sorry` in `lean/AnalysisBase/Domains/RectangleParts.lean` (namespace
`AnalysisBase.Domains`), reusing `AnalysisBase.Domains.RectangleCalculus`
(`rect_continuousOn_partials` and `rect_hasDerivAt_interior`). Every theorem signature in
`docs/proposals/ABGU-RECTANGLE-PARTS.md` was verified to match `RectangleParts.lean` character for
character.

## What Was Stated and Proved

Twelve public theorems in `lean/AnalysisBase/Domains/RectangleParts.lean` (no `sorry`, no new
axioms, no metaprogramming, zero linter warnings):

1. `rect_frontier_eq`: `frontier (Icc a b ×ˢ Icc c d) = (Icc a b ×ˢ Icc c d) \ (Ioo a b ×ˢ Ioo c d)`,
   bridging Mathlib's `frontier` with the closed-minus-open rectangle boundary used in the paper's
   draft challenge (`boundaryRect`).
2. `rect_ibp_weak_fst`, `rect_ibp_weak_snd`: Weak-flux integration by parts with explicit boundary
   terms in the first (`t`) and second (`x`) variables on `Icc a b ×ˢ Icc c d` (`a < b`, `c < d`),
   for `G` continuous on the closed rectangle with interior slice `HasDerivAt` equal to `G'` and
   `IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume`, tested against `g` of class `ContDiffOn ℝ 1` on
   the closed rectangle. Bundles `IntegrableOn` for both bulk integrals and `IntervalIntegrable`
   for the boundary integral.
3. `rect_ibp_fst`, `rect_ibp_snd` (Task item 1): `C¹` integration by parts with explicit boundary
   terms in `t` and in `x`, deduced directly from `rect_ibp_weak_fst` / `rect_ibp_weak_snd` via
   `RectangleCalculus.rect_continuousOn_partials` and `RectangleCalculus.rect_hasDerivAt_interior`.
4. `rect_ibp_weak_zero_boundary_fst`, `rect_ibp_weak_zero_boundary_snd` (Task item 4): Zero-boundary
   weak-flux integration by parts in `t` and in `x` when `g = 0` on `frontier (Icc a b ×ˢ Icc c d)`,
   bundling `IntegrableOn` for both bulk integrals.
5. `rect_ibp_zero_boundary_fst`, `rect_ibp_zero_boundary_snd` (Task item 2): Zero-boundary `C¹`
   integration by parts in `t` and in `x` when `g = 0` on `frontier (Icc a b ×ˢ Icc c d)`,
   bundling `IntegrableOn` for both bulk integrals.
6. `rect_ibp_self_fst`, `rect_ibp_self_snd` (Task item 3): Self integration by parts
   `∫ z in Ioo a b ×ˢ Ioo c d, g_t z * g z = 0` and `∫ z in Ioo a b ×ˢ Ioo c d, g_x z * g z = 0`
   for `g ∈ C¹([a, b] × [c, d])` vanishing on `frontier (Icc a b ×ˢ Icc c d)`, bundling
   `IntegrableOn`.
7. `rect_eq_zero_of_integral_eq_zero` (Task item 5): If `f` is continuous and nonnegative on
   `Icc a b ×ˢ Icc c d` (`a < b`, `c < d`) and `∫ z in Ioo a b ×ˢ Ioo c d, f z = 0`, then
   `∀ z ∈ Icc a b ×ˢ Icc c d, f z = 0`.

## What Mathlib and the Library Already Had

- **Mathlib** provides:
  - One-variable integration by parts with interior two-sided derivatives and continuity up to the
    endpoints: `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`.
  - Fubini's theorem (`MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`) and
    almost-everywhere slice integrability (`Integrable.prod_left_ae`, `Integrable.prod_right_ae`).
  - Zero-integral vanishing for a.e.-nonnegative integrable functions
    (`MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`) and open-set equality from a.e. equality
    for continuous functions (`MeasureTheory.Measure.eqOn_open_of_ae_eq`).
  - Two-dimensional divergence theorems (`MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le`,
    `MeasureTheory.integral2_divergence_prod_of_hasFDerivAt`), which were not needed because Fubini
    + `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt` directly proves the stronger
    weak-flux form (4) and yields all `C¹` forms (1)–(3) as immediate corollaries.
- **Library (`AnalysisBase.Domains.RectangleCalculus`)** provides `rect_continuousOn_partials` and
  `rect_hasDerivAt_interior`, which we reuse directly by name.
- **Why `AnalysisBase.Domains.box_integration_by_parts_zero_boundary` does not apply directly:**
  `box_integration_by_parts_zero_boundary` (`lean/AnalysisBase/Domains/BoxIntegrationByParts.lean`)
  is stated on `Fin (n + 1) → ℝ` rather than `ℝ × ℝ`, uses ambient `fderiv ℝ`, and requires
  `∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` and `∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x` (requiring a `C¹`
  extension to an open neighborhood of the closed box). Here, classical solutions are only
  `ContDiffOn ℝ 1` on `Icc a b ×ˢ Icc c d` with within-rectangle derivatives `fderivWithin`, and
  the weak-flux form (4) does not even assume `G` is `C¹`—only continuous on the closed rectangle
  and slice-differentiable in one coordinate on the open interior with an integrable derivative.

## What Is Left

Nothing. All five requested results (in both coordinates where applicable) are proved without
`sorry`.

## New Definitions

None. Only standard Mathlib definitions are used; no new public definitions require owner approval.

## Where the Paper's Argument Needed More Than It Says

1. **Integrability of flux derivatives (`G'`):** In Theorem 1.2 (`uniq. assoc. prob.`, lines
   633–637), the paper integrates $(F_j^2 - F_j^1)_t (\varphi^2 - \varphi^1)$ and
   $(F_m^2 - F_m^1)_x (\varphi^2 - \varphi^1)$ by parts using only the existence of the interior
   partial derivatives $(F_j^i)_t$ and $(F_m^i)_x$. To make the Lebesgue integrals over $\Omega$
   honest (non-vacuous) and justify Fubini's theorem and slicewise 1D IBP, the weak-flux theorems
   explicitly require `IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume`.
2. **Non-degeneracy of the rectangle (`a < b`, `c < d`):** Required both for `UniqueDiffOn` on
   `Icc a b ×ˢ Icc c d` and for `closure (Ioo a b ×ˢ Ioo c d) = Icc a b ×ˢ Icc c d` in
   `rect_eq_zero_of_integral_eq_zero` (which would fail on a degenerate rectangle where the open
   interior is empty).
3. **Explicit integrability conclusions:** Every IBP theorem bundles `IntegrableOn` for both bulk
   integrals and `IntervalIntegrable` for the boundary term so that no equality holds vacuously via
   Mathlib's `0`-by-default integral convention.

## Uncertainties

None.

## Verification

All checks ran sequentially in `~/WorkLocal/lean4mfg/delegated/ABGU-RECTANGLE-PARTS`:

- `lake build AnalysisBase.Domains.RectangleParts check_axioms`: `Build completed successfully (9054 jobs)` (zero linter warnings in `RectangleParts.lean`).
- `lake exe check_axioms AnalysisBase.Domains.RectangleParts`: `check_axioms: OK (52 declarations)`.
- `python3 tools/mfg.py check`: `check_replay: OK (10831 declarations in 461 modules)`, `check_axioms: OK (9992 declarations)`, `coherence: 456 notes, 0 problems`.
