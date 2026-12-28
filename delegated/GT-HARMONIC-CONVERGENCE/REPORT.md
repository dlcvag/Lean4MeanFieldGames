# Report: GT-HARMONIC-CONVERGENCE

## Summary

Formalized all four requested theorems from Chapter 2 of D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics, Springer, 2001) in `lean/PDEBase/Elliptic/HarmonicConvergence.lean`:

- **`PDEBase.Elliptic.gt_harnack_inequality`** (Theorem 2.5, p. 16): for an open preconnected set `Ω` and bounded `Ω' ⊂⊂ Ω` (`closure Ω' ⊆ Ω`), there exists `C ≥ 0` depending only on `E`, `Ω'`, and `Ω` such that every nonnegative harmonic function `u` on `Ω` satisfies `sSup (u '' Ω') ≤ C * sInf (u '' Ω')`. Both `Ω' = ∅` (where `sSup ∅ = sInf ∅ = 0`) and `sInf (u '' Ω') = 0` (where the pointwise bound forces `u = 0` on `Ω'`) are handled cleanly without extra hypotheses.
- **`PDEBase.Elliptic.gt_harmonicOnNhd_iff_spherical_mean_value`** (Theorem 2.7, p. 21): a continuous function `u` on an open set `Ω` in a nontrivial finite-dimensional real inner product space `E` is harmonic on `Ω` if and only if for every ball `B_R(y)` with `R > 0` and `closedBall y R ⊆ Ω`, `u y = ⨍ θ : sphere (0 : E) 1, u (y + R • (θ : E)) ∂μ.toSphere`.
- **`PDEBase.Elliptic.gt_harmonicOnNhd_of_tendstoUniformlyOn`** (Theorem 2.8, p. 21): the uniform limit `v` on an open set `Ω` of a sequence `(u n)` of harmonic functions on `Ω` is harmonic on `Ω`.
- **`PDEBase.Elliptic.gt_harnack_convergence`** (Theorem 2.9, p. 22): a monotone increasing sequence `(u n)` of harmonic functions on an open preconnected set `Ω` that is bounded above at some point `y ∈ Ω` converges uniformly on every bounded subset `Ω'` with `closure Ω' ⊆ Ω` to a harmonic function `v` on `Ω`.

## Reuse of Existing Library & Proof Routes

- Reused `PDEBase.Interface.Harmonic` exports only (`harnack_inequality`, `harmonic_average_toSphere_eq`, `harmonic_setAverage_ball_eq`, `harmonicOnNhd_of_setAverage_ball_eq`), with no direct imports from TauCeti.
- For Theorem 2.7's converse, instead of the book's Poisson-integral route, we integrated the spherical mean-value identity over radii in polar coordinates via Mathlib's `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` to obtain the solid-ball mean-value property and applied `harmonicOnNhd_of_setAverage_ball_eq`.
- For Theorem 2.8, we passed the solid-ball mean-value identity to the uniform limit and applied `harmonicOnNhd_of_setAverage_ball_eq`.
- Statement proposals and design notes are recorded in `docs/proposals/GT-HARMONIC-CONVERGENCE.md`.
- **New definitions:** none.
- **Unfinished items:** none.

## Verification

- `lake build PDEBase.Elliptic.HarmonicConvergence check_axioms`: succeeded (0 errors, 0 lint warnings).
- `lake exe check_axioms PDEBase.Elliptic.HarmonicConvergence`: `check_axioms: OK (17 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11351 declarations in 472 modules)`, `check_axioms: OK (10512 declarations)`, both book PDFs built, `coherence: 549 notes, 0 problems`).
