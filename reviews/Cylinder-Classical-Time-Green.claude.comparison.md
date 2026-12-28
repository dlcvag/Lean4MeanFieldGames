# Fidelity comparison: Cylinder-Classical-Time-Green

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Source read: Brezis (2011), Chapter 8, Corollary 8.10, printed p. 215 (PDF p. 230, `pdftotext`), equation (11). Chapter 8 standing assumptions: I an interval, 1 ≤ p ≤ ∞. For u, v ∈ W^{1,p}(I): ∫_y^x u v' = u(x)v(x) − u(y)v(y) − ∫_y^x u'v for all x, y in the closure of I. For C^1 functions on the closed interval this is the classical product rule plus the fundamental theorem of calculus (Remark 6, p. 204: C^1(Ī) functions are W^{1,p}(I) functions with classical derivative; Brezis' Remark 2, p. 264 for several variables).

Nothing printed treats a cylinder (0,T) × 𝕋^d, spatially periodic C^1 tests, or integrates (11) against a torus measure. The note's Fidelity section says "Cor. 8.10 ... equation (11), integrated in space. No extra hypotheses are needed." I classify the note as a project lemma (the classical special case of the AC cylinder formula), judged by the mathematics.

## Setting used

Definitions from the project's `Spec/Sobolev/Cylinder.lean`: `C1PeriodicTest d` is a structure (toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, `contDiff : ContDiff ℝ 1 toFun`, `periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))`) with integer-lattice periodicity in x (`Spec/Domains/Torus.lean`, `IsPeriodic`); `toCylinder` evaluates through the measurable cell section `cylinderSection d z = (z.1, torusSection d z.2)` with the half-open unit cell (0,1]^d; `timeDeriv φ z = fderiv ℝ φ (cylinderSection d z) (1, 0)`. The measures are `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)` and normalized Haar `torusMeasure d`. This is the project's periodic-cylinder analogue of Brezis's setting: allowed by plan.md section 14 "The setting" ("Sobolev spaces live on open Ω ⊆ ℝ^d, on ℝ^d, on the torus and on space-time cylinders"), the "Torus trial" paragraph ("Cylinders use restricted Lebesgue measure in time times that spatial measure") and D3 (pending_decisions.md line 13). Own sketch below.

## Statement against Lean

Statement: T ≥ 0, u, v periodic C^1 cylinder tests; ∫ u ∂_t v dμ = ∫_{𝕋^d} u(T,x)v(T,x)dx − ∫_{𝕋^d} u(0,x)v(0,x)dx − ∫ (∂_t u) v dμ.

Lean (`green_c1`): `{d} {T} (hT : 0 ≤ T) (u v : C1PeriodicTest d)` and `∫ z, u.toCylinder z * v.timeDeriv z ∂cylinderMeasure d T = ∫ x, u.toCylinder (T, x) * v.toCylinder (T, x) ∂torusMeasure d − ∫ x, u.toCylinder (0, x) * v.toCylinder (0, x) ∂torusMeasure d − ∫ z, u.timeDeriv z * v.toCylinder z ∂cylinderMeasure d T`. Matches the Statement; the symbol ∂_t u in the Statement is the classical time derivative, `timeDeriv`, whose definition is the linked note [[Cylinder-Test-Function]].

## Truth of the printed Statement (own proof sketch)

u and v are globally C^1 and spatially periodic, so t ↦ u(t, x) and v are C^1 on ℝ for each x, and u, v, ∂_t u, ∂_t v are continuous and bounded on [0,T] × [0,1]^d, hence essentially bounded for μ (`continuous_comp_cylinderSection_memLp_top`). Fibrewise product rule and FTC: ∫_0^T (u ∂_t v + ∂_t u v)(t,x)dt = (uv)(T,x) − (uv)(0,x). Integrating over x ∈ 𝕋^d with Fubini (bounded integrands on a finite measure) gives the claim. For T = 0 the cylinder is null and the two boundary terms cancel. `fderiv` is the genuine derivative (C^1 globally), so no junk 0. The section evaluates u at the representative in (0,1]^d; the integral over the torus of this representative equals the integral over the cell, and the slice at time T uses the same section, so the boundary integrals are the integrals of the periodic functions over a period cell. True.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | ruled | Torus dimension; plan.md section 14 (torus and cylinders), D3 (pending_decisions.md line 13). |
| T : ℝ, hT : 0 ≤ T | ruled | Interval [0,T] of the cylinder (the Statement says T ≥ 0); plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as in the row above. |
| u : C1PeriodicTest d, with fields toFun, contDiff : ContDiff ℝ 1 toFun, periodic | ruled | Periodic C^1 tests are the classical special case; the C^1 class corresponds to Brezis' Remark 6 (p. 204) for C^1(Ī) in 1D; the structure's three fields are the test class adopted in D3. plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as above. |
| v : C1PeriodicTest d (fields as above) | ruled | Same as the row for u: plan.md section 14 (The setting) and D3 (pending_decisions.md line 13). |
| conclusion: the identity | ruled | Integral over the torus of formula (11) (y = 0, x = T), both boundary terms kept, in the periodic cylinder setting; plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as above (setting ruling). |

No `excess` row: the tests carry no hypothesis beyond the project's test class (C^1, periodic), and there is no printed form that they restrict.

## Traps of step 4

- Junk values: none. `fderiv` genuine because C^1; all integrands bounded and measurable (continuous composed with the measurable section), so all integrals are honest. No `eLpNorm` or `sSup`.
- Vacuity: tests exist (u = 1, u = t, the bubble t(T − t)); the identity is nontrivial for T > 0 (u = t, v = 1: the left side is ∫ t·0 = 0 and the right side is T − 0 − T = 0).
- Restriction of the source's class: no printed statement; the Statement says "No extra hypotheses are needed", which is true here.
- Statement stands alone: the Statement relies on the linked notes [[Cylinder-Test-Function]] (periodic C^1 cylinder tests, ∂_t u), [[Cylinder-Measure]] and [[Torus-Measure]]; every symbol is defined in a linked note, and all mathematics is in LaTeX. Acceptable.
- Mathlib restatement: no. The proof is `green` plus compactness facts, not one or two Mathlib lemmas.
- Fidelity-section accuracy: Cor. 8.10, eq. (11), printed p. 215 confirmed. The statement that it is "integrated in space" is accurate.

Verdict: PASS

Reasons: a derived project lemma (classical C^1 case of the fibrewise formula on the periodic cylinder), true as ordinary mathematics with no junk integral, matching the Lean binder by binder; the periodic-cylinder setting is covered by plan.md section 14 and D3, with the proof sketch above showing the adapted statement holds.
