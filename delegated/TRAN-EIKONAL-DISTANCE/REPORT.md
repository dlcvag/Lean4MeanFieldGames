# Report: TRAN-EIKONAL-DISTANCE

## Summary

Formalized Exercise 8 (`Exercise Eikonal`, `chapter1-HJ.tex`, lines 601–611) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: for any open set `U ⊆ ℝⁿ` with nonempty
boundary `frontier U` (in particular, any bounded open nonempty set `U ⊆ ℝⁿ` with `n > 0`), the
distance to the boundary `u x = Metric.infDist x (frontier U)` is `1`-Lipschitz, vanishes on
`frontier U`, and is a static viscosity solution of `‖Du‖ - 1 = 0` in `U`.

Files written:
- `lean/PDEBase/HamiltonJacobi/EikonalDistance.lean`
- `docs/proposals/TRAN-EIKONAL-DISTANCE.md`
- `delegated/TRAN-EIKONAL-DISTANCE/REPORT.md`

## What was stated and proved

All declarations live in `PDEBase.HamiltonJacobi`
(`lean/PDEBase/HamiltonJacobi/EikonalDistance.lean`):

1. `infDist_frontier_isStaticViscositySolution_eikonal`: for any open set `U ⊆ ℝⁿ` with
   `(frontier U).Nonempty`, `u x = Metric.infDist x (frontier U)` satisfies `LipschitzWith 1 u`,
   `∀ x ∈ frontier U, u x = 0`, and `IsStaticViscositySolution U (fun _ _ p => ‖p‖ - 1) u`.
2. `infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded`: for `0 < n` and any bounded
   open nonempty set `U ⊆ ℝⁿ`, proves `(frontier U).Nonempty` (using connectedness of `ℝⁿ` and
   `Uᶜ.Nonempty` from boundedness and `0 < n`) and applies the general theorem.

## What Mathlib or the library already had

- Static viscosity definitions: `PDEBase.HamiltonJacobi.StaticViscosity`.
- Fréchet super- and subdifferentials: `AnalysisBase.Convex.FrechetDifferentials`.
- Triangle inequality for `infDist` and vanishing on the set: Mathlib's
  `Metric.infDist_le_infDist_add_dist`, `Metric.infDist_zero_of_mem`,
  `Metric.infDist_le_dist_of_mem`.
- Distance attainment on a closed nonempty set in a proper space: Mathlib's
  `IsClosed.exists_infDist_eq_dist`.
- Checked `lean/AnalysisBase/Domains/` (`SignedDistance.lean`, `C2CollarEikonal.lean`): those
  files work with `C²` collar neighborhoods and classical gradients of signed distance functions,
  whereas the viscosity eikonal theorem holds without any smoothness of `frontier U`.

## What is left and why

- **Uniqueness on bounded domains:** As noted in `TASK.md`, the library does not yet have a
  comparison principle on bounded domains, so uniqueness among continuous functions on `closure U`
  vanishing on `frontier U` is omitted.

## New definitions needing owner approval

None.

## Proof description and notes

- **`1`-Lipschitz and boundary values:** `Metric.infDist_le_infDist_add_dist` gives
  `LipschitzWith 1 u`; `Metric.infDist_zero_of_mem` gives `u = 0` on `frontier U`.
- **Subsolution (`‖p‖ ≤ 1` for `p ∈ D⁺u(x)`):** Proved in the helper lemma
  `norm_le_of_mem_frechetSuperdiff_of_lipschitzWith` by testing the Fréchet superdifferential
  inequality along `h = (-t) • p` for small `t > 0` using `LipschitzWith 1 u`.
- **Supersolution (`1 ≤ ‖p‖` for `p ∈ D⁻u(x)`):** For `x ∈ U`, `IsClosed.exists_infDist_eq_dist`
  gives `y ∈ frontier U` with `u x = dist x y > 0` (since `U` is open, `y ∉ U`, so `y ≠ x`).
  For small `t ∈ (0, 1]`, `u (x + t • (y - x)) ≤ dist (x + t • (y - x)) y = (1 - t) * u x`.
  Testing `p ∈ D⁻u(x)` along `h = t • (y - x)` gives `-⟪p, y - x⟫ ≥ (1 - ε) ‖y - x‖`, and
  Cauchy–Schwarz yields `‖p‖ ≥ 1 - ε` for all `ε > 0`, hence `1 ≤ ‖p‖`.
- **No smoothness needed:** Smoothness of `frontier U` is not used. In the bounded version,
  `0 < n` excludes `n = 0` where a bounded open nonempty `U` equals `Set.univ` and has
  `frontier U = ∅`.

## Misprints and open questions

- No new misprints were found in `chapter1-HJ.tex`, lines 601–611.

## Verification

- `lake build PDEBase.HamiltonJacobi.EikonalDistance check_axioms`: passed.
- `lake exe check_axioms PDEBase.HamiltonJacobi.EikonalDistance`: `check_axioms: OK (48 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23467 declarations in 1060 modules)`,
  `check_axioms: OK (18754 declarations)`, `coherence: 986 notes, 0 problems`).
