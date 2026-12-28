# Fidelity comparison: Cylinder-Classical-Spatial-Green

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Source read: Brezis (2011), Corollary 8.10, printed p. 215 (PDF p. 230, `pdftotext`), equation (11): for u, v ∈ W^{1,p}(I) on an interval, ∫_y^x u v' = u(x)v(x) − u(y)v(y) − ∫_y^x u'v. Also Remark 2 on p. 264 (C^1 ∩ L^p functions of several variables are in W^{1,p}(Ω) with classical derivatives), read on PDF p. 279. Chapter standing assumption 1 ≤ p ≤ ∞.

Nothing printed states a spatial integration by parts for periodic functions on a torus, or on a cylinder. The note says "Cor. 8.10 ... applied coordinatewise; a periodic-cylinder adaptation". I classify the note as a project lemma (derived from the 1D formula by Fubini plus the cancellation of the boundary terms by periodicity), judged by the mathematics.

## Setting used

Same definitions as in the other cylinder notes: `C1PeriodicTest d` (globally C^1 on ℝ × EuclideanSpace ℝ (Fin d), integer-periodic in x for each t), `toCylinder` through `cylinderSection` (the half-open unit cell (0,1]^d), `spaceDeriv φ i z = fderiv ℝ φ (cylinderSection d z) (0, EuclideanSpace.single i 1)`, `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)` with normalized Haar measure. A periodic cylinder analogue of the Euclidean setting; allowed by plan.md section 14 "The setting" ("Sobolev spaces live on open Ω ⊆ ℝ^d, on ℝ^d, on the torus and on space-time cylinders"), "Torus trial" ("Cylinders use restricted Lebesgue measure in time times that spatial measure") and D3 (pending_decisions.md line 13).

## Statement against Lean

Statement: T ∈ ℝ, u, v periodic C^1 cylinder tests, i ∈ {1..d}: ∫ (∂_i u) v dμ = −∫ u ∂_i v dμ.

Lean (`spatial_green_c1`): `(T : ℝ) (u v : C1PeriodicTest d) (i : Fin d)`, `∫ z, u.spaceDeriv i z * v.toCylinder z ∂cylinderMeasure d T = −∫ z, u.toCylinder z * v.spaceDeriv i z ∂cylinderMeasure d T`. Matches the Statement exactly (note that no time-face condition and no hypothesis on T is needed).

## Truth of the printed Statement (own proof sketch)

For T ≤ 0 the cylinder measure is 0, both sides are 0. For T > 0: the tests and their derivatives are continuous, spatially periodic, and bounded on [0,T] × [0,1]^d, so the integrands are bounded and measurable on a finite measure space (Fubini applies, `integrable_mul_test`). For each time t the slice functions f = u(t,·) and g = v(t,·) are C^1 and integer-periodic on ℝ^d. The product fg is C^1 and periodic, so ∫_{(0,1]^d} ∂_i(fg) = 0: integrate in x_i first by FTC over a period, the boundary values at x_i = 0 and x_i = 1 coincide by periodicity. Hence ∫_cell (∂_i f) g = −∫_cell f ∂_i g, and the torus integral equals the cell integral (the cell bridge is measure preserving, `UnitAddTorus.measurableEquivPiIoc`). Integrate in t. For d = 0 there is no index i, so the statement is empty. True, no junk (`fderiv` genuine since C^1 globally, all integrals of bounded functions).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | ruled | Torus dimension; plan.md section 14 and D3 (pending_decisions.md line 13). |
| T : ℝ (no hypothesis) | ruled | The cylinder carrier with all real T; for T ≤ 0 both sides are 0 (empty open interval). plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as in the row above. |
| u : C1PeriodicTest d (fields toFun, contDiff : ContDiff ℝ 1 toFun, periodic) | ruled | Periodic C^1 test class of D3; plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as above. |
| v : C1PeriodicTest d (same fields) | ruled | Same as the row for u: plan.md section 14 (The setting) and D3 (pending_decisions.md line 13). |
| i : Fin d | source | Coordinate index; the formula is applied coordinatewise as the Fidelity section says. |
| conclusion: the identity | ruled | Periodic form of integration by parts on the cylinder; plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as above (setting ruling). |

No `excess` row: no hypothesis beyond the project's test class.

## Traps of step 4

- Junk values: none. `fderiv` is genuine on a globally C^1 function; the integrands are bounded measurable, so Bochner integrals are honest. No `eLpNorm`, `sSup` or `finrank`.
- Vacuity: tests exist (constants, products of trigonometric functions); for T > 0 and a nonconstant test the identity is nontrivial (u = sin(2πx_1), v = cos(2πx_1)).
- Restriction of the source's class: no printed cylinder statement, so none restricted. The Lean class (C^1 periodic) is the classical class, a subset of what a Sobolev version would cover, but no Sobolev version is claimed or printed.
- Statement stands alone: relies on the linked notes [[Cylinder-Test-Function]], [[Cylinder-Measure]] for the symbols; acceptable.
- Mathlib restatement: no. The proof (`lean/AnalysisBase/Sobolev/CylinderGreen.lean`, `spatial_green_c1`) uses `integral_prod` and the project's periodic cell integration by parts `periodic_cell_integration_by_parts_c1`; not one or two Mathlib lemmas.
- Fidelity-section accuracy: Cor. 8.10, p. 215 confirmed. "For T ≤ 0 both sides vanish": correct.

Verdict: PASS

Reasons: a derived project lemma (periodic integration by parts on the cylinder, declared as an adaptation of Cor. 8.10 applied coordinatewise), true as ordinary mathematics with honest integrals, matching the Lean binder by binder; the setting is covered by plan.md section 14 and D3, and my sketch above shows the adapted statement is true.
