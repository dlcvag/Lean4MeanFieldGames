# Report: GT-RIESZ-POTENTIAL

## Summary

Implemented the Riesz potential estimates and `C¹` potential representation / Morrey oscillation estimates from D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics, Springer, 2001), Chapter 7, Sections 7.8–7.9:

- **`lean/AnalysisBase/Sobolev/RieszPotentialLp.lean`**
  - `AnalysisBase.Sobolev.rieszPotential` — new definition `(V_μ f)(x) = ∫ y in Ω, ‖x - y‖^{n(μ - 1)} * f y` (**requires owner approval**).
  - `AnalysisBase.Sobolev.lintegral_rpow_le_bathtub` — bathtub / rearrangement inequality `(7.32)`.
  - `AnalysisBase.Sobolev.gt_rieszPotential_lp_bound` — **Lemma 7.12** (pp. 159–160), proving both a.e. integrability of the Riesz potential integrand and the sharp `L^p → L^q` estimate `(7.34)` for `1 ≤ p ≤ q ≤ ∞`, `δ = p⁻¹ - q⁻¹ < μ ≤ 1`.
  - `AnalysisBase.Sobolev.gt_rieszPotential_morrey_bound` — **Lemma 7.18** (p. 165), proving pointwise integrability and bound `(7.47)` for functions satisfying the Morrey ball-integral condition `(7.46)` via layer-cake/Tonelli without Stieltjes integration.
- **`lean/AnalysisBase/Sobolev/PotentialRepresentation.lean`**
  - `AnalysisBase.Sobolev.gt_potential_representation_c1_compactSupport` — **Lemma 7.14** (p. 161), proving integrability and the gradient potential representation for `C¹` functions with compact support.
  - `AnalysisBase.Sobolev.gt_convex_potential_estimate_c1` — **Lemma 7.16** (pp. 162–163), proving both the `ℝ≥0∞` integral estimate and (under integrability) the real-valued oscillation estimate against averages over measurable `S ⊆ Ω` for `C¹` functions on convex bounded `Ω`.
  - `AnalysisBase.Sobolev.gt_morrey_oscillation_c1` — **Theorem 7.19** (p. 165), proving the Morrey oscillation estimate `|u x - u y| ≤ C(n, α) * K * R^α` on every ball `ball x₀ R ⊆ Ω` (without requiring `ball x₀ (2 * R) ⊆ Ω`, by combining Lemmas 7.16 and 7.18 on interior half-radius balls and telescoping along a geometric chain of interior balls).
- **`docs/proposals/GT-RIESZ-POTENTIAL.md`** — full proposal listing all 5 proposed results with exact Lean signatures, note names, and design rationale.

## Design Notes & New Definitions Needing Owner Approval

1. **New definition needing owner approval:** `AnalysisBase.Sobolev.rieszPotential` in `lean/AnalysisBase/Sobolev/RieszPotentialLp.lean`. Every theorem using `rieszPotential` proves integrability of the underlying integrand alongside the norm or pointwise bound so that no Bochner integral is vacuous.
2. **Scope (`C¹` vs general-domain Sobolev spaces):** Because `W^{1,1}(Ω)` and `W₀^{1,1}(Ω)` on general Euclidean domains are not yet on `main`, Lemmas 7.14 and 7.16 and Theorem 7.19 are formulated for `C¹` functions (`ContDiff ℝ 1` with `HasCompactSupport` for Lemma 7.14, and `∀ z ∈ Ω, ContDiffAt ℝ 1 u z` for Lemma 7.16 and Theorem 7.19).
3. **Reuse:** Reuses `lintegral_ball_sub_norm_rpow`, `ball_ae_eq_closedBall`, and `lintegral_rpow_le_measure_mul` from `AnalysisBase.Sobolev.MorreyC1Riesz`, and Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd` / `Measure.toSphere`.

## Verification

All checks passed with zero `sorry`, zero custom axioms, and zero linter warnings:

- `lake build AnalysisBase.Sobolev.RieszPotentialLp AnalysisBase.Sobolev.PotentialRepresentation check_axioms`: `Build completed successfully (9055 jobs).`
- `lake exe check_axioms AnalysisBase.Sobolev.RieszPotentialLp AnalysisBase.Sobolev.PotentialRepresentation`: `check_axioms: OK (76 declarations)`
- `python3 tools/mfg.py check`: `check_replay: OK (11410 declarations in 473 modules)`, `check_axioms: OK (10571 declarations)`, `coherence: 549 notes, 0 problems` (exit code 0).
