# UPSTREAM-CONVEX Report

## Summary

Created all 10 upstream Mathlib definition notes for `AnalysisBase/Convex` and `AnalysisBase/Monotone`:

1. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Convex.md` (`Convex`, `def`)
2. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Differentiable.md` (`Differentiable`, `def`)
3. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Has-Deriv-Within-At.md` (`HasDerivWithinAt`, `def`)
4. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Has-FDeriv-At.md` (`HasFDerivAt`, `def`)
5. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Interval-Integrable.md` (`IntervalIntegrable`, `def`)
6. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Lipschitz-On-With.md` (`LipschitzOnWith`, `def`)
7. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Strict-Convex-On.md` (`StrictConvexOn`, `def`)
8. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Weak-Dual.md` (`WeakDual`, `def`)
9. `docs/proposals/upstream/AnalysisBase/Convex/Mathlib-Weak-Dual-To-Strong-Dual.md` (`WeakDual.toStrongDual`, `def`)
10. `docs/proposals/upstream/AnalysisBase/Monotone/Mathlib-Is-Coercive.md` (`IsCoercive`, `def`)

## Observations

- `StrictConvexOn 𝕜 s f` bundles `Convex 𝕜 s` as its first conjunct, and requires a scalar action of `𝕜` on the codomain, so extended-real functions are tested on their finite domain after `.toReal`.
- `IntervalIntegrable f μ a b` is defined on the half-open intervals `(a, b]` and `(b, a]` so that adjacent interval integrals add cleanly for general measures with atoms; for Lebesgue measure (`volume`) this coincides with integrability on `[min a b, max a b]`.
- `WeakDual 𝕜 E` and `StrongDual 𝕜 E` are distinct type synonyms for `E →L[𝕜] 𝕜` carrying different `TopologicalSpace` instances, linked by the identity linear equivalence `WeakDual.toStrongDual`.

## Verification

- Copied `docs/proposals/upstream/` into `vault/` and ran `python3 tools/mfg.py coherence`: the missing upstream declarations count dropped from 186 to 176 (by all 10 declarations), with zero problems reported on the 10 new notes.
- Ran `python3 tools/mfg.py book --all`: the book built cleanly with zero statement or link errors.
- Restored `vault/` and `book/` so only the 10 allowed files under `docs/proposals/upstream/` and `delegated/UPSTREAM-CONVEX/REPORT.md` are created.
