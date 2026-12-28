# Fidelity comparison: Lebesgue-Besicovitch-Closed-Balls

Auditor: codex. Date: 2026-11-23. Independent statement audit.

## Source premises recorded before opening the formal targets

Source: bibliography key `evansgariepy2015`, Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), section 1.7.1, Theorem 1.32, printed pp. 53-54 (PDF pp. 69-70). The source quantifies over a Radon measure mu on R^n and a scalar function f in L1_loc(R^n,mu). Definition 1.9(iii) means a Borel-regular outer measure finite on every compact set. Definitions 1.13-1.14 and the notation on pp. 25-26 mean a mu-measurable extended-real function with integral of |f| finite on every compact set; hence f is finite mu-almost everywhere. Functions are not identified modulo almost-everywhere equality in the source notation. For mu-almost every x, the mu-average of f over the closed ball B(x,r) tends to f(x) as positive r tends to zero. The section defines an average only when 0<mu(E)<infinity and the integral exists. The closed-ball convention is also explicit in the preceding covering and differentiation sections. The exceptional null set may depend on f and mu; convergence is for all sufficiently small positive radii, not a selected subsequence. No global finite mass, absolute continuity with respect to Lebesgue measure, or global integrability is assumed.

## Source against note and note against Lean

The citation resolves to the original theorem: printed p. 53 states Theorem 1.32 and p. 54 completes the proof. I also visually checked both pages, including the average convention above the theorem. The note accurately changes notation from Radon outer measures to locally finite Borel measures on Euclidean space. These encode the same measures for this purpose: finite-on-compact Borel measures on R^n are Radon, and the associated outer measure provides the completion used for almost-everywhere measurability. This is not a restriction to measures having a Lebesgue density. Local integrability supplies measurability up to completion and finite absolute integral on compact sets.

The source permits extended-real values on a null set, whereas the Statement expressly chooses real-valued representatives and the Fidelity section discloses this. This does not lose the a.e. conclusion: exhaust space by compact balls, so the exceptional sets where the source's f is infinite form a null countable union; replace those values by 0, apply the real theorem, and the original conclusion follows off that null set. The value at a null-set point is not asserted to be recovered. No arbitrary representative is picked inside the formal statement.

`lean/AnalysisBase/Lp/LebesgueBesicovitch.lean:40` and the corresponding challenge have identical hypotheses and conclusion. `nhdsWithin 0 (Ioi 0)` is precisely r->0+; `closedBall` is the source's closed ball, and `forall-a.e. x` matches its quantifier. The Statement explicitly states the zero convention for zero or infinite denominators. It asks for local, not global, integrability. The dimension n=0 is harmless: the space is a singleton, a locally finite measure has finite mass, and positive-mass averages equal the function; zero mass gives an empty a.e. requirement.

## Binder and hypothesis table

No project-defined structure, bundle or predicate occurs in the target. The finite-neighborhood and integrability conditions below expose the meanings of the upstream assumptions, so their content is not mistaken for mere typing.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : Nat | source | Euclidean dimension; the zero-dimensional case follows by the singleton calculation above. |
| mu : Measure (EuclideanSpace R (Fin n)) | source | Radon measure represented on the Borel sigma-algebra. |
| IsLocallyFiniteMeasure mu | standing | Source Definition 1.9(iii), finiteness on compact sets, equivalent here to local finiteness. |
| x in IsLocallyFiniteMeasure.finiteAtNhds | standing | Finite measure on a neighborhood of every point. |
| finiteAtNhds : forall x, mu.FiniteAtFilter (nhds x) | standing | Exact upstream field, equivalent to compact finiteness in Euclidean space. |
| f : EuclideanSpace R (Fin n) -> R | standing | Real representative of the source's locally summable scalar function; infinity can occur only on a null set in the source. |
| hf : LocallyIntegrable f mu | source | f in L1_loc(mu). |
| z in LocallyIntegrable f mu | source | Integrability near every point; equivalent to integrability on every compact set. |
| IntegrableAtFilter f (nhds z) mu | source | Local absolute integrability, including a.e. measurability. |
| x in the a.e. conclusion | source | Almost every center, with one null exceptional set depending on f and mu. |
| r : R in the limiting function | source | Positive ball radii approaching zero. |
| y in the set integral | source | Integration variable over the centered closed ball. |
| Canonical Euclidean norm, Borel measurable space and real scalar instances | typing | Fixed upstream instances encode the expressly stated geometry and sigma-algebra, not additional free hypotheses. |

## Definition checks, junk values and nonvacuity

The upstream `LocallyIntegrable` body requires local Bochner integrability, not merely existence of an integral notation. Its equivalence with compactwise integrability is `MeasureTheory.locallyIntegrable_iff` in `Mathlib/MeasureTheory/Function/LocallyIntegrable.lean:332`. For real values this means the source's local summability; the integral of |f| is finite. Every closed ball is compact, so f is integrable on each one. Thus the zero value assigned to a nonintegrable Bochner integral cannot be used to obtain the conclusion.

The upstream average in `Mathlib/MeasureTheory/Integral/Average.lean:279` is integration against normalized restricted measure; its `setAverage_eq` form is `(mu.real E)^(-1)` times the integral over E. Closed balls have finite measure here. Outside the support, a zero-mass denominator is possible, but the complement of the support is a countable union of zero-mass open sets and hence null. For every point in the support and every r>0, the open r-ball has positive measure, so the closed r-ball does too. The a.e. statement therefore uses genuinely normalized averages, not a zero fallback. The average's body and scalar carrier are correct, it respects a.e. equality of integrands, it characterizes the source average wherever needed, and it makes no arbitrary choice. Its total zero fallback is disclosed and irrelevant on the full-measure set. These are theorem dependencies, not a new project definition being approved.

For a direct nonvacuous witness take Lebesgue measure and f identically 1: all closed positive-radius balls have positive finite volume and their average is 1. For a singular witness take a Dirac mass at a; for every locally integrable f the positive-radius average centered at a is f(a), and a is the only relevant point. The zero measure case is correctly vacuous, without making the theorem itself vacuous. Null-set changes of f preserve both integrals and the a.e. conclusion after enlarging the exceptional null set.

No derivative or representative-dependent norm is involved. The scalar target is complete; there is no unmentioned Banach-valued assumption, false Linfinity duality, compact-support-on-a-restriction error, or weak-L1 compactness assertion. The target proves the full closed-ball differentiation result, not only convergence along a sequence. Its general measure setting is needed for singular measures and matches the source.

## Witness dependence, upstream claim and mechanical warnings

There are no numerical constants or existential analytic witnesses in the conclusion. The implicit null set depends on f and mu (and the fixed dimension), but not on r; it is chosen once for all radii. The `restates_mathlib` claim is correct: the production proof directly applies `VitaliFamily.ae_tendsto_average` from `Mathlib/MeasureTheory/Covering/Differentiation.lean:856` to `Besicovitch.vitaliFamily mu`, then composes with `Besicovitch.tendsto_filterAt`. That composition converts the Vitali-family filter to all shrinking closed balls and adds no regularity assumption. The upstream theorem's Banach target requirement is satisfied by R.

`python3 tools/mfg.py coherence` reported no warning for this statement and no nullary-Prop warning. The command failed only on the stale generated book edition; its unrelated open-task warnings and general upstream-note count do not affect this comparison. No build or audit-record command was run, and no other comparison was read.

Verdict: PASS
The source, note, challenge and production declaration agree, including local integrability, the general Radon measure, closed balls and the a.e./positive-radius quantifiers. The note discloses total-average conventions, and the hypotheses rule out junk integrals and zero denominators at the relevant points.
