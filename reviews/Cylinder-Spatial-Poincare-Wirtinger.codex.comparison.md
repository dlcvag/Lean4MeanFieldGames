# Fidelity comparison: Cylinder-Spatial-Poincare-Wirtinger

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Evans, literature/books/foundations/Evans2010.pdf, §5.8.1 Theorem 1, printed p. 290 (PDF 305, visually checked): for each bounded connected open U⊂Rⁿ with C¹ boundary and each 1≤p≤∞, there exists C=C(n,p,U), uniform over u∈W¹ᵖ(U), bounding ‖u-average_U u‖ₚ by ‖Du‖ₚ. Brezis, literature/books/foundations/Brezis2011.pdf, Comments on Chapter 9, 3(A), printed pp. 312–313 (PDF 327–328), gives the mean-subtracted inequality for connected C¹ open sets and the same exponents (boundedness is not restated there). Means use normalized Lebesgue measure. Neither source prints a time-dependent spatial-mean inequality on a periodic cylinder, nor specifies a constant uniform over cylinder length. Such a claim requires a slice-wise argument and Fubini.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — the disclosed periodic spatial adaptation has the correct weak-derivative content, uniform constant, and degenerate cases.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `d : ℕ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Periodic spatial dimension; zero dimension is explicitly included. |
| `T : ℝ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Finite horizon parameter; the measure is zero if T≤0. |
| `p : ℝ≥0∞` | typing | Extended exponent, including infinity. |
| `hp : 1 ≤ p` | ruled (docs/SPEC_CHANGES.md, 6 December 2026, CylinderPoincare endpoints) | Full norm range 1≤p≤∞; source connected-domain range also includes infinity. |
| `f : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Arbitrary value representative on the cylinder. |
| `g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Family of candidate spatial derivatives; no time derivative. |
| `hf : MemLp f p (cylinderMeasure d T)` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Value is Lᵖ on the finite cylinder. |
| `hg : ∀ i, MemLp (g i) p (cylinderMeasure d T)` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every spatial derivative is Lᵖ. |
| `i : Fin d` in `hg` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every spatial direction. |
| `hweak : ∀ i, HasWeakSpaceDeriv (T := T) i f (g i)` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every spatial weak identity uses the same horizon T. |
| `i : Fin d` in `hweak` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Every coordinate relation is required. |
| `HasWeakSpaceDeriv` conjunct `Integrable f μ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Ordinary L¹ integrability; follows already from hf and finite μ. |
| `HasWeakSpaceDeriv` conjunct `Integrable (g i) μ` | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | Ordinary L¹ integrability; follows from hg. |
| `HasWeakSpaceDeriv` universal integral identity | ruled (pending_decisions.md, D1 and D3; plan.md, section 14) | For every test φ, ∫gᵢφ=−∫f∂ᵢφ; no zero time-face premise. |
| `i : Fin d` in the conclusion sum | typing | Finite sum of coordinate Lᵖ norms, not a sum of function values. |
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

The sources give connected Euclidean-domain mean subtraction with an unspecified full-gradient constant. The note explicitly identifies its periodic cylinder adaptation, the per-time spatial mean, the sum of coordinate norms, the explicit nonoptimal d, and absence of a time derivative. D1/D3 and plan.md section 14 authorize precisely this concrete periodic/cylinder setting; the independent proof below verifies the adaptation. It is not presented as a verbatim Evans or Brezis theorem. Evans's actual printed range includes infinity as well as Brezis's; the note's highlighting of Brezis is not an exclusion claim about Evans.

Read `lean/AnalysisBase/Sobolev/CylinderPoincare.lean:382` and `Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean:23`. The source text explicitly passes `(T := T)` to `HasWeakSpaceDeriv`; its omission in the note's pretty-printed implicit arguments is harmless. The left norm subtracts ∫f(t,y)dμ_d(y), independently for each time. Since μ_d has mass one, no missing volume factor is present. The right side is d times the sum of the cylinder norms of gᵢ. Its coefficient depends only on d, not on T,p,f or the chosen derivative representatives. All hypotheses are stated in the note, including integrability of almost every slice rather than all slices.

## Independent proof of the adaptation and endpoints

For a smooth periodic scalar F on a unit cell, write F(x)−F(y) as a telescoping sum along coordinate segments. Average y, use Jensen/Minkowski and FTC in each coordinate. Product Lebesgue measure on the cell gives ‖F−mean F‖ₚ≤∑ᵢ‖∂ᵢF‖ₚ for 1≤p<∞; the segment length is at most one. The infinity version follows by bounding each coordinate increment by its derivative supremum. The weaker coefficient d in the target is valid for d≥1. For weak data, periodic convolution proves the finite-p statement by convergence of both value and weak derivatives in Lᵖ. At infinity, convolution still contracts the essential derivative bounds and converges in L¹ (the torus is finite), so an a.e.-convergent subsequence passes the uniform oscillation bound to the limit. This does not assume W¹∞ norm-density. Equivalently one can use the Lipschitz representative.

Separated time-space tests, countable dense spatial test families and Fubini give the spatial weak identities for almost every time simultaneously for all spatial tests. Apply the torus estimate there. Minkowski in time gives the sum of full-cylinder derivative norms for finite p; essential bounds give the same at infinity. This even proves coefficient 1 in positive dimension, so the stated d is safe. The proof does not require differentiability in time.

If d=0, the torus is a point of mass one, so f(t,x) equals its spatial mean and the left side is zero, matching the empty sum and factor zero. If T≤0 the cylinder measure is zero. These cases are explicitly named in the Statement and do not conceal the nontrivial positive-dimensional, positive-time case.

## Nonvacuity and total integrals

For T>0,d≥1, f(t,x)=sin(2πx₀), g₀=2πcos(2πx₀), other gᵢ=0 gives a nonconstant admissible example for every p. A bounded discontinuous time multiplier is also allowed and confirms that no time derivative has been hidden in the test family. Constants satisfy the estimate by cancellation of the mean.

Finite cylinder measure and hf,hg imply ordinary L¹ integrability for every p≥1. Fubini gives integrable spatial slices a.e.; the total integral's fallback value on exceptional slices or outside (0,T) cannot affect the norm. The spatial mean is a.e. measurable, and Jensen gives its Lᵖ control. Thus the left norm is finite as well; the result is not merely a comparison of infinities.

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
