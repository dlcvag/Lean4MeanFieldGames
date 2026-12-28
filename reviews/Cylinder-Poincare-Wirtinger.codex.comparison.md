# Fidelity comparison: Cylinder-Poincare-Wirtinger

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Evans, literature/books/foundations/Evans2010.pdf, §5.8.1 Theorem 1, printed p. 290 (PDF 305, visually checked): for each bounded connected open U⊂Rⁿ with C¹ boundary and each 1≤p≤∞, there exists C=C(n,p,U), independent of u, such that every u∈W¹ᵖ(U) satisfies ‖u-average_U u‖ₚ≤C‖Du‖ₚ. The mean is normalized Lebesgue integral. Brezis, literature/books/foundations/Brezis2011.pdf, Comments on Chapter 9, 3(A), printed pp. 312–313 (PDF 327–328), states the same mean-subtracted estimate for connected C¹ open sets and 1≤p≤∞; boundedness is not repeated in that sentence, but a finite positive-volume mean and the usual bounded-domain use must not be silently extended to arbitrary unbounded domains. Neither prints a periodic-cylinder formula or its constants. Scalar real functions and ordinary Euclidean weak gradients are the conventions.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — the bundled graph imposes exactly the disclosed weak derivatives, and the mean-subtracted estimate has the claimed dimension/time dependence.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `d : ℕ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Spatial torus dimension, including d=0. |
| `T : ℝ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Unnormalized time length. |
| `hT : 0 < T` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Positive cylinder mass and nonzero denominator in its mean. |
| `p : ℝ≥0∞` | typing | Exponent encoding. |
| `[Fact (1 ≤ p)]` | ruled (docs/SPEC_CHANGES.md, 6 December 2026, CylinderPoincare endpoints) | The sole fact field is 1≤p; no finite-exponent restriction. |
| `Fact.out : 1 ≤ p` | ruled (docs/SPEC_CHANGES.md, 6 December 2026, CylinderPoincare endpoints) | Explicit content of the typeclass wrapper. |
| `u : SobolevGraph d T p` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Any element of the adopted first-order weak graph. |
| `u.val : Jet d T p` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | A finite family of native Lᵖ classes. |
| `Jet` index `none` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Value class f, with Lᵖ membership inherent in CylinderLp. |
| `Jet` index `some none` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Weak time derivative class gₜ in Lᵖ. |
| `Jet` index `some (some i)` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Each spatial derivative class gᵢ in Lᵖ. |
| `i : Fin d` in the spatial jet | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every spatial coordinate. |
| `u.property : u.val ∈ weakGraph d T p` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Intersection of the weak-equation kernels; unpacked in the following rows. |
| `weakGraph` kernel index `i : Option (Fin d)` | typing | none selects time, some j selects space. |
| `weakGraph` test subtype value `φ : C1PeriodicTest d` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | All tests for the selected derivative equation. |
| `weakGraph` test subtype property `i = none → φ.InteriorTime T` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Zero time faces required only when differentiating in time. |
| `InteriorTime` conjunct `φ.VanishesAt 0` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | The time test is zero at the initial face. |
| `InteriorTime` conjunct `φ.VanishesAt T` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | The time test is zero at the terminal face. |
| `x` in `VanishesAt s : ∀ x, φ(s,x)=0` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every spatial point at the specified face; this is not a condition on u. |
| `weakGraph` time kernel equality | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | ∫gₜφ+∫f∂ₜφ=0 for every admissible time test. |
| `weakGraph` spatial kernel equality | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | ∫gⱼφ+∫f∂ⱼφ=0 for every spatial test without face restrictions. |
| `i : Fin d` in the conclusion sum | typing | Finite sum of the spatial derivative norms. |
| `φ : C1PeriodicTest d` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every periodic C¹ cylinder test, not an existentially chosen small test family. |
| `C1PeriodicTest.toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Real-valued Euclidean extension of the test. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Global C¹ regularity of that extension. |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t,x))` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Integer-lattice periodicity in space only. |
| `t : ℝ` in periodicity | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every time, with no temporal periodicity. |
| `k : Fin d → ℤ` in `IsPeriodic` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every integer spatial translation. |
| `x : EuclideanSpace ℝ (Fin d)` in `IsPeriodic` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every spatial point; test values agree after translation. |
| `Cell d` representative value `x : Fin d → ℝ` | typing | Upstream measurable quotient coordinates, not a restriction on f. |
| `Cell d` field `∀ i, x i ∈ Ioc 0 1` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Adopted half-open unit-cell convention, one representative of each torus point. |
| `i : Fin d` inside the cell field | typing | Coordinate index for the representative convention. |
| `z,w : ℝ × UnitAddTorus (Fin d)` in integrands | typing | Dummy variables of the product measure. |
| `y : UnitAddTorus (Fin d)` in the spatial mean | typing | Dummy variable of normalized Haar measure. |

## Source against note; note against Lean

The note explicitly states that neither source prints its periodic-cylinder formula or constants. It explains the adopted product measure, the split derivatives, and the nonoptimal d+1. This is a concrete geometric adaptation under pending_decisions.md D1/D3 and plan.md section 14, independently justified below. It makes no claim that a general bounded C¹ Euclidean domain has this exact constant. Both exponent endpoints are covered; Evans's printed p. 290 also includes infinity, as confirmed visually.

Read `lean/AnalysisBase/Sobolev/CylinderPoincare.lean:542` (target immediately following the sharp estimate) and `Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean:35`. The projections are value at `none`, time derivative at `some none`, and spatial derivative i at `some (some i)`. They are not interchanged, and the graph's maximum norm is not substituted for the separate eLpNorm terms. The mean is exactly T⁻¹∫f over the cylinder, whose total mass is T. The conclusion coefficient is (d+1)(T‖gₜ‖ₚ+∑ᵢ‖gᵢ‖ₚ), with ordinary ENNReal embedding of the positive real T. There is no existential constant allowed to vary with u; the only dependence is the stated d,T, uniformly across p and all graph elements.

## Independent proof of the constants and generalized setting

Let m(t)=∫f(t,x)dμ_d. The time weak equation tested with φ(t,x)=η(t) shows that m has weak derivative h(t)=∫gₜ(t,x)dμ_d; Jensen gives ‖h‖_{Lᵖ(0,T)}≤‖gₜ‖_{Lᵖ(cylinder)}. The one-dimensional absolutely continuous representative satisfies |m(t)−m(s)|≤∫₀ᵀ|h|. Averaging s and then taking the time norm gives ‖m−average m‖ₚ≤T‖h‖ₚ: for finite p the factors T^(1/p) and T^(1−1/p) multiply to T, and for infinity the pointwise bound is T‖h‖∞. Fubini identifies average m with T⁻¹∫f.

For almost every time, spatial weak identities follow from separated tests and a countable dense family. On the unit torus, telescope coordinate increments and apply FTC, averaging and Minkowski, to get the Poincaré estimate for smooth functions, with a bound no worse than d∑ᵢ‖gᵢ‖ₚ in d≥1. Periodic convolution extends it to finite p. At infinity convolution contracts essential bounds and converges in L¹, so an a.e. subsequence passes the pointwise bound to the limit; no W¹∞ norm-density is needed. Integrating in time gives ‖f−m‖ₚ≤d∑ᵢ‖gᵢ‖ₚ. Triangle inequality proves the stronger bound T‖gₜ‖ₚ+d∑ᵢ‖gᵢ‖ₚ, and increasing both coefficients to d+1 gives the target. For d=0, the spatial centered term vanishes and the interval argument alone gives the stated coefficient 1.

## Graph body, carrier and hidden hypotheses

In `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean:158`, `Jet` is only a finite product of `CylinderLp` classes. `weakGraph` intersects kernels of continuous test-pairing maps. Its membership says precisely the time and space identities in the table, with the integrability already supplied by native Lᵖ membership on the finite measure. The internal conjugate exponent is used to construct bounded pairings against bounded tests; it adds no assumption about a dual representation of L∞. All of the local boundedness proofs are proved terms, not extra fields requiring an estimate from the caller. `SobolevGraph` is the subtype of this submodule; no Poincaré inequality, zero mean, zero trace, existence theorem or unspecified `Prop` is a field. The production equivalence `mem_weakGraph_iff` at `lean/AnalysisBase/Sobolev/Cylinder.lean:210` corroborates this direct unfolding.

Body: PASS for the intersection-of-kernels graph and its coordinate projections. Carrier/type: PASS for finite products of native Lᵖ equivalence classes, followed by the weak-equation subtype. Representative independence: PASS because bounded test pairings descend to a.e. classes, the projections are class projections, and integrals/norms are a.e.-invariant. Characterization: PASS; this is the ordinary first-order periodic cylinder Sobolev graph with no value boundary condition, as the test-family argument below shows. Arbitrary choice: PASS; choosing a representative of an Lᵖ class affects none of the expressions in the conclusion. The statement does not use the separate canonical-time-representative or initial-slice definitions and cannot inherit a fallback from those proof tools.

## Nonvacuity and junk-value checks

The zero graph element always exists. More substantively, f(t,x)=t has gₜ=1, all gᵢ=0, and satisfies the time identity by integration by parts because φ vanishes at both time faces. It has nonzero oscillation, lies in every allowed Lᵖ on the finite cylinder, and has nonzero terminal value; this tests both content and absence of an unintended zero-terminal boundary condition. Smooth periodic spatial sine functions with their actual derivatives give independent spatial examples when d≥1.

T>0 prevents division by zero. Every graph component is Lᵖ with p≥1 on a finite measure, so all means and bounded-test pairings are integrable and all right-hand norms finite. The centered value is also Lᵖ. The T=0 case is intentionally excluded rather than normalized by a junk inverse. No degeneracy of d=0 makes the entire theorem vacuous: then its time estimate remains nontrivial.

## Definition audit of the shared cylinder layer

Read `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean` and `lean/AnalysisBase/Spec/Domains/Torus.lean`, rather than trusting their names. The adopted model is recorded in pending_decisions.md D1/D3 and docs/CYLINDER_SOBOLEV.md.

- Body: PASS. `torusMeasure` is the product of normalized unit-circle Haar measures. `cylinderMeasure` is restricted Lebesgue on (0,T) times that probability measure; its mass is max(T,0). `C1PeriodicTest` has exactly the three fields listed in the table. Its value, time derivative and spatial derivative are obtained by evaluating the globally C¹ periodic extension at the chosen cell representative. The actual derivatives are `fderiv` applied to (1,0) or (0,eᵢ), respectively. The weak-derivative equations have the integration-by-parts minus sign.
- Carrier/type: PASS. The base is ℝ times a d-dimensional unit quotient torus. It is not an ambient Euclidean null hypersurface, and time is not normalized. `Cell` uses (0,1] in each coordinate, including a mass-one singleton when d=0. Real scalar functions are the stated target.
- Independence of representatives: PASS. Periodic C¹ functions and their derivatives are invariant under integer spatial shifts, so evaluation via `torusSection` is independent of which lift represents a quotient point. Changing f or a derivative on a cylinder null set does not change any bounded-test pairing, norm, or cylinder mean. Fubini preserves the spatial means for almost every time, which suffices for a cylinder norm.
- Characterization: PASS. The tests include all separated compactly supported-in-time smooth tests with arbitrary smooth periodic spatial factor. They therefore detect the ordinary distributional derivative, not a weaker average-only derivative. Conversely ordinary weak derivatives satisfy these tests: use time cutoffs; for spatial derivatives the cutoff creates no differentiated-time error, and for time derivatives zero face values make the cutoff error tend to zero. The C¹ test and derivative are bounded on the compact time-cell closure, so L¹ data justify the limit. No boundary condition is imposed on f.
- Arbitrary choice or junk value: PASS. The half-open section is discontinuous at cell cuts but is measurable, and periodicity removes its mathematical effect. Differentiation is done before evaluating the section; the definition never differentiates the discontinuous section. `contDiff` guarantees genuine derivatives. Integrable functions paired with bounded tests yield genuine integrals. Upstream quotient representative choices affect only null sets in the resulting expressions, never the estimates.

## Mechanical checks and known traps

The export is current. The production and challenge exported signatures are identical, including the project-definition closure read above. `mfg.py coherence` produces no warning or problem for this note and no argument-free project `Prop` in its closure. It reports two unrelated stale built-book editions and a global upstream-note backlog. No build, record mutation or other system's comparison was used. The completed file is checked with `mfg.py audit-form`.

These are scalar real estimates, not vector-valued differentiability claims. Nothing asserts L∞ duality with L¹ or weak subsequence compactness in L¹. The infinity argument does not require norm-density of smooth functions in W¹∞. The compact-support trap is avoided by inspecting the actual periodic test family and the zero-time-face conditions, rather than inferring support from a restricted measure.
