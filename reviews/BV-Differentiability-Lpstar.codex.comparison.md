# Fidelity comparison: BV-Differentiability-Lpstar

Auditor: codex.

## Source reconstruction (written before opening the note or Lean)

Source: `literature/books/foundations/EvansGariepy2015.pdf`, bibliography key
`evansgariepy2015`, revised edition (2015). Theorem 6.1 is on printed p. 258
(PDF p. 274); its proof ends on p. 260. Section 6.1.1, p. 257, fixes the
meaning of the derivative using Section 5.1, pp. 194–197.

For every scalar real function f in BV_loc(R^n), for Lebesgue-almost every
x in R^n, the normalized L^{1*} norm on B(x,r) of
f(y) - f(x) - Df(x) dot (y-x) is o(r) as r decreases to zero through positive
radii. Here 1* = n/(n-1); Definition 4.7, p. 162, defines the Sobolev
conjugate for 1 <= p < n. Thus the displayed finite-exponent expression
has n >= 2. The chapter does not separately print an infinity-norm version
of Theorem 6.1 for n = 1. Such an endpoint must be justified as an endpoint
reading or consequence, rather than obtained by real division by zero.
The proof also obtains the normalized L1 remainder = o(r), equation (**)
on p. 260, before the Sobolev estimate.

Standing assumptions: Euclidean norm, scalar-valued functions, Lebesgue
measure, and actual representatives (Definition 5.1 explicitly does not
identify functions agreeing almost everywhere). B(x,r) is the closed
Euclidean ball (notation p. 293); replacing it by its interior in Lebesgue
integrals or essential suprema has no effect. The barred integral means
integral divided by the positive finite volume of that ball.

BV_loc means local L1 integrability and finite distributional variation on
every relatively compact open subset (Definition 5.2). Theorem 5.1 gives
a locally finite Radon measure mu and a mu-measurable vector field sigma,
with norm sigma = 1 mu-almost everywhere, such that for every compactly
supported C1 vector field phi, integral f div(phi) = -integral phi dot sigma dmu.
The vector measure [Df] = sigma mu decomposes into its absolutely continuous
part Df times Lebesgue measure and its singular part. Df is a locally L1
vector field, defined up to Lebesgue null sets, and is not the classical
pointwise derivative of an arbitrary representative.

Quantifiers: f is arbitrary subject only to BV_loc; the null exceptional set
may depend on f and chosen representatives. x lies outside that set; every
sufficiently small positive real r participates in the limit; y is the
integration/essential-supremum variable. The slope is the density Df(x),
fixed independently of r, not a slope chosen separately for each ball.
No uniform rate in x or f, and no extra global integrability, continuity,
or absence of a singular derivative is assumed. Any proof constants in
Sobolev estimates depend only on dimension; the limit statement introduces
no such constant. Section 5.10.1, pp. 245–247, supplies the essential
variation characterization and local essential boundedness on the line.

## Source against note, and note against Lean

Verdict: PASS

Both named mathematical statements match their asserted sources: the
critical-exponent conclusion is Theorem 6.1, p. 258, with its finite
exponent made explicit; the L1 conclusion is equation (**) in Step 4,
p. 260. The note carefully explains the use of decomposition data,
actual representatives, positive-radius limits and open balls. The
source's finite conjugate is defined for 1 < d; the separate endpoint
note handles d = 1, so an application-relevant endpoint is not dropped.

The exact signatures occur at
`lean/AnalysisBase/BoundedVariation/BVDifferentiability.lean:93` and
`lean/AnalysisBase/BoundedVariation/BVDifferentiability.lean:113`, and at
`Challenges/AnalysisBase/BoundedVariation/BVDifferentiability.lean:57`
and `Challenges/AnalysisBase/BoundedVariation/BVDifferentiability.lean:77`.
For d >= 2 the inner exponent is (d:real)/((d:real)-1), the outer
exponent is its reciprocal ((d:real)-1)/(d:real), and the entire average
is multiplied by `ENNReal.ofReal r⁻¹`. There is no natural-number
subtraction in these exponents. The L1 version omits both powers,
as it should. The conclusion is the full o(r) remainder, not an
existential approximate slope or just an unscaled limit.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` in `bv_ae_lpstar_differentiable` | standing | Euclidean dimension of Theorem 6.1. |
| `hd : 2 ≤ d` | standing | The finite conjugate 1* = d/(d-1) is defined by Definition 4.7 only when 1 < d; the one-dimensional endpoint has its own note. |
| `d : ℕ` in `bv_ae_l1_differentiable`, including zero | ruled (plan.md section 14, The setting) | Explicit Euclidean calculus, with a harmless zero-dimensional extension described by the note and justified below; positive dimensions are the printed proof's setting. |

**Dimension and generality check.** The source's Step 4 proof gives the L1
estimate in every positive dimension, before any critical Sobolev
exponent enters. In dimension zero, E 0 is a singleton, y = x, and
f(y)-f(x)-inner(g(x),y-x) is identically zero; therefore the whole
expression vanishes for every positive radius. This independently
proves the permitted extension, without any zero-integral fallback.
For d >= 2, both real exponents are strictly positive and finite and
the critical exponent is greater than one. Thus neither exponent-zero
nor division-by-zero conventions can trivialize the target.

**Independent scaling check.** At a good point let u be the remainder.
Lebesgue differentiation of g and vanishing singular density give
|Du|(B(x,r)) = o(r^d); the source's Step 4 gives average_B |u| = o(r).
The BV Poincare estimate on the ball gives

    (average_B |u|^(d/(d-1)))^((d-1)/d)
      <= C_d |Du|(B) / r^(d-1) + C_d average_B |u| = o(r).

This both verifies the source-to-target scaling and confirms the
constants are dimension-dependent only. It does not require global BV
or global L1. Compact containment in the whole space is automatic.
The open-ball and closed-ball Lebesgue averages are equal, because the
sphere is null in positive dimension; in dimension zero both balls
with positive radius contain the unique point.

The pinned Mathlib lower average is a lower integral divided by the
restricted measure's total mass (`Mathlib/MeasureTheory/Integral/Average.lean:71`,
with `laverage_eq` and the set-average identity at lines 114 and 128).
For our finite positive-volume balls this is precisely the source's
normalized integral. The measurable nonnegative remainder, or its
positive power, cannot acquire zero merely from nonintegrability:
in that case its lower integral is infinity. The positive powers and
positive finite prefactor preserve infinity. Convergence to zero
therefore entails eventual finiteness. No `toReal` converts infinity
to zero in either conclusion.

**Nonblocking corrections to explanatory prose, not to the statements.**
The audit found two inaccuracies outside the note's Statement:

1. `vault/AnalysisBase/BoundedVariation/BV-Differentiability-Lpstar.md:55`
   says volume(B)^((d-1)/d) is r times a constant. It is a dimension
   constant times r^(d-1). For example, in d = 3 it scales as r^2,
   not r. The correct scaling above still yields o(r); the Lean
   signatures have the correct exponents.
2. Lines 49 and 70 attribute `D f^epsilon = D eta_epsilon * [Df]` to
   the book. Printed p. 259 instead gives
   `D f^epsilon = D eta_epsilon * f = eta_epsilon * [Df]`.
   For f(t) = t, the derivative of its mollification is 1, whereas
   convolution of D eta with Lebesgue measure is 0, so the extra D
   would be false. The displayed integral formula for the derivative
   in the same note uses eta, correctly. The source page image and
   the formal targets do not contain this erroneous assertion.

These are proof-commentary corrections; neither changes a hypothesis,
definition, exponent or conclusion in either audited Statement, and
neither is a new source misprint. I have recorded them here without
editing the note, as requested. The actual source misprint in row 11
of `paper_registry/misprints/EvansGariepy2015.md`, the misplaced bar
around the singular variation on printed p. 260, is confirmed by the
page image and affects no theorem statement. The Theorem 6.1 citation,
anchor and page are correct, as is the separate citation of (**).

## Binder and hypothesis inventory

The following table expands all project definitions reachable from the target
signatures. The source's Section 5.1 supplies the derivative data as standing
notation, not as independent regularity assumptions on f. Each nested binder
and test-field condition is listed. For the Lpstar note, shared rows apply to
both named theorems; the dimension rows below distinguish them. For the line
note, E means E 1 throughout.

| Binder or hypothesis | Classification | Source meaning or justification |
|---|---|---|
| `f : E d → ℝ` (respectively `E 1 → ℝ`) | source | Arbitrary scalar BV_loc function, Theorem 6.1. |
| `hf` | source | Definition 5.2(i), local integrability and finite local variation. |
| `V : Set (E d)` in `hf` | source | Every relatively compact open subdomain. |
| `IsOpen V` in `hf` | source | Open subdomain in Definition 5.2(i). |
| `IsCompact (closure V)` in `hf` | source | Relative compactness in the whole Euclidean space. |
| `MemBV V f`: `Integrable f (volume.restrict V)` | source | The local L1 requirement. |
| `MemBV V f`: `variation V f < ⊤` | source | Finite supremum of distributional divergence pairings. |
| `μ : Measure (E d)` | standing | The positive Radon variation measure of Section 5.1. |
| `σ : E d → E d` | standing | Polar vector field for the derivative measure. |
| `g : E d → E d` | standing | Locally integrable density of the absolutely continuous part, printed Df. |
| `N : Set (E d)` | standing | Null carrier for the singular part in Lebesgue decomposition. |
| `hμK` | standing | Local finiteness of the Radon measure. |
| `K : Set (E d)` in `hμK` | standing | Arbitrary compact set. |
| `IsCompact K` in `hμK` | standing | Sets on which the Radon measure is finite. |
| `hσm : AEStronglyMeasurable σ μ` | standing | Theorem 5.1's measurable polar vector; equivalent to completion-measurability in finite dimension. |
| `hσ` | standing | Unit polar vector μ-almost everywhere, Theorem 5.1(i). |
| `x` under `∀ᵐ x ∂μ` in `hσ` | standing | The μ-almost-everywhere qualifier, not a Lebesgue qualifier. |
| `hrep` | standing | Theorem 5.1(ii)'s distributional integration by parts. |
| `φ : E d → E d` in `hrep` | standing | Every compactly supported C1 vector test on the whole space. |
| `ContDiff ℝ 1 φ` in `hrep` | standing | C1 regularity of the test. |
| `HasCompactSupport φ` in `hrep` | standing | Compact support in the whole space; no domain boundary is present. |
| `x` in each integral of `hrep` | typing | Dummy integration variable. |
| `hN : MeasurableSet N` | standing | Borel null carrier can be selected in the Lebesgue decomposition. |
| `hN0 : volume N = 0` | standing | Singularity with respect to Lebesgue measure. |
| `hac : μ.restrict Nᶜ ≪ volume` | standing | Remaining variation measure is absolutely continuous. |
| `hg : LocallyIntegrable g volume` | standing | Section 5.1 explicitly has Df in local L1. |
| `hdec` | standing | Equality of the absolutely continuous vector measures, tested locally on Borel sets. |
| `K : Set (E d)` in `hdec` | standing | Arbitrary local compact container. |
| `IsCompact K` in `hdec` | standing | Ensures finite integrals of the measures being identified. |
| `A : Set (E d)` in `hdec` | standing | Arbitrary Borel test set inside the compact container. |
| `MeasurableSet A` in `hdec` | standing | Equality of Borel measures. |
| `A ⊆ K` in `hdec` | standing | Local test of the measure equality; compact exhaustion recovers it everywhere. |
| `x` in the integrals of `hdec` | typing | Dummy vector-integration variable. |
| `x : E d` in the conclusion's `∀ᵐ` | source | Lebesgue-almost every base point. |
| `r : ℝ` and `𝓝[>] 0` | source | Limit along all positive radii tending to zero. |
| `y : E d` in the remainder average or essential supremum | source | Variable in B(x,r). |
| `d : ℕ` in the definition of `E` | typing | Euclidean dimension parameter; no new premise. |
| `d`, `Ω`, `u` in `MemBV` and `variation` | typing | Dimension, domain and function arguments instantiated by `d`, `V`, `f`. |
| `φ : UnitField d Ω` in the supremum | source | The full collection of admissible vector tests in Definition 5.1. |
| `UnitField.d` and `UnitField.Ω` parameters | typing | Dimension and open domain of the test collection. |
| `UnitField.val : E d → E d` | source | The vector test itself. |
| `UnitField.regular : ContDiff ℝ 1 val` | source | C1 test regularity. |
| `UnitField.compact : HasCompactSupport val` | source | Compact support of the test. |
| `UnitField.inside : tsupport val ⊆ Ω` | source | The compact support lies inside the open domain, not merely in its closure. |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | source | Pointwise unit bound used in the defining supremum. |
| `x : E d` in `UnitField.bound` | source | Every point; the bound outside Ω follows from vanishing there. |
| `x` in the variation integral | typing | Dummy integration variable. |
| `d`, `φ`, `x` arguments of `div` | typing | Dimension, C1 vector test and evaluation point. |
| `i : Fin d` in the divergence sum | standing | Trace of the derivative in Euclidean coordinates. |
| `d`, scalar function, `i`, `x` arguments of `coordDeriv` | typing | Coordinate derivative of a component of the C1 test. |
| `y` in the component function `fun y => φ y i` | typing | Dummy argument used to take a coordinate derivative. |

No further project bundle occurs in the statement closure. In particular,
`ScalarTest` and `HasBVGradient` in the same Spec file are not reached by
these statements. The internal proof bundle `BVDecomp` is not a target
hypothesis, but I also checked it against the public assumptions:

| Binder or hypothesis | Classification | Correspondence |
|---|---|---|
| `BVDecomp` parameters `d`, `f`, `μ`, `σ`, `g`, `N` | typing | The already listed data, packaged without new data. |
| `BVDecomp.hfloc` | source | Local L1 of f follows from `hf` by compact neighbourhoods. |
| `BVDecomp.hμK` | standing | Exactly the public `hμK`, with the same K and compactness binders. |
| `BVDecomp.hσm` | standing | Exactly `hσm`. |
| `BVDecomp.hσ` | standing | Exactly `hσ`, including its μ-almost-everywhere binder. |
| `BVDecomp.hrep` | standing | Exactly `hrep`, including all three test binders. |
| `BVDecomp.hN` | standing | Exactly `hN`. |
| `BVDecomp.hN0` | standing | Exactly `hN0`. |
| `BVDecomp.hac` | standing | Exactly `hac`. |
| `BVDecomp.hg` | standing | Exactly `hg`. |
| `BVDecomp.hdec` | standing | Exactly `hdec`, including K, compactness, A, measurability and containment. |

## Definitions, witnesses and nonvacuity

Definition checks concern `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:23`
through line 54, and the meaning of the explicit decomposition data.

* **Body: PASS.** `E` is EuclideanSpace with its Euclidean norm. `div` is
  the trace of the derivative in the standard orthonormal coordinates.
  `UnitField` expresses exactly C1 compactly supported vector tests with
  norm at most one. `variation` is the supremum of the nonnegative parts
  of the integral pairings; the zero field belongs and negation preserves
  the test collection, so this equals the source's supremum and the
  supremum of absolute pairings. `MemBV` requires integrability as well
  as finite variation. The data identify the ac derivative density, not
  an arbitrary vector field or a classical derivative of f.
* **Carrier/type: PASS.** Actual real-valued functions on finite-dimensional
  Euclidean space match the source. Variation and remainder norms take
  values in extended nonnegative reals, correctly retaining infinity.
  A Borel measure finite on compacts is locally finite and Radon here;
  Euclidean compact exhaustion also supplies sigma-finiteness.
* **Independence of representatives: PASS.** Variation and the vector
  distribution depend only on the Lebesgue class of f. Changing f on a
  null set affects f(x) only on that set; integrals and essential suprema
  in y are unchanged. Changing σ on a μ-null set or g on a Lebesgue-null
  set leaves the conclusion valid outside a corresponding null set.
  Test fields are actual C1 functions, so there is no quotient derivative
  ambiguity. These results do not assert equality at every base point
  for all representatives simultaneously.
* **Characterization: PASS.** Globally defined tests with compact support
  contained in an open V coincide with the source's C1_c(V) after zero
  extension. Finite variation on every relatively compact open V and
  local L1 is precisely BV_loc. Theorem `bvLoc_iff_memBV` at
  `lean/AnalysisBase/BoundedVariation/StructureTheorem.lean:29` records
  this equivalence. Distributional uniqueness identifies σ μ with [Df].
  The null carrier N and `hac` split it into singular and ac parts.
  Equality of the vector integrals in `hdec` on every Borel subset of
  compact sets uniquely determines g almost everywhere by exhaustion;
  it is stronger than testing only whole balls and is not a free slope.
  The unit norm of σ ensures μ is the variation measure and μ restricted
  to N is the singular variation. All BV functions admit these data:
  the source's structure and decomposition theorems, and the explicit
  Lean construction `BVDecomp.exists_of_bvLoc` in
  `lean/AnalysisBase/BoundedVariation/BVDifferentiability.lean:77`, agree.
* **Arbitrary choice/junk dependence: PASS.** No chosen pointwise derivative
  is used in the conclusion. The tuple is universally quantified over
  all representations satisfying the identities. Different admissible
  densities agree almost everywhere, so no arbitrary choice affects the
  theorem. `Classical.choose` is not being used to select a convenient
  slope or a good point in its statement.

The hypotheses are satisfiable: f = 0, μ = 0, σ = 0, g = 0 and N empty
satisfy every clause, including the vacuous unit condition only for the
zero measure. More substantively, every affine f(y) = a dot y + b admits
μ = norm(a) times volume, σ = a/norm(a) when a is nonzero, g = a, N empty;
its remainder vanishes identically. For a = 0 use μ = 0. These functions
need not be globally integrable. Singular derivatives are allowed: on
the line f = indicator of (0,infinity), μ = Dirac(0), σ = 1, g = 0,
N = {0} meet the identities, and the conclusion holds away from 0.
Thus the hypotheses do not covertly restrict BV to Sobolev or smooth
functions. These are mathematical witness checks; no new Lean witness
file was created under the read-only audit scope.

## Junk values, traps, and dependencies of the conclusion

The Bochner integrals in the hypotheses are legitimate. On the compact
support of a C1 test, f is integrable and div φ is bounded, while φ is
bounded and σ has norm one almost everywhere for a measure finite on
compacts. For `hdec`, σ is integrable on A intersect N-complement by
`hμK`, `hσm` and `hσ`; g is integrable on A by local integrability and
compactness of K. Consequently equalities in the hypotheses cannot
hold just because two nonintegrable integrals are assigned zero.

`fderiv` occurs only in `coordDeriv` for the C1 test fields; the regularity
fields prevent its nondifferentiability fallback. The slope g(x) is not
`fderiv f x`. The positive-radius filter discards r = 0 and negative
radii. Every positive-radius ball has strictly positive finite volume,
so reciprocal-volume averages cannot vanish from an infinite or zero
normalizing measure. This also holds for dimension zero, whose Euclidean
space is a singleton of Haar volume one.

The conclusion fixes g before x and r; g(x) does not vary with radius.
The exceptional null set can depend on f and the data, and the small
radius for a given error tolerance can depend on x, f and its density,
as in the source. There is no claimed uniform rate or conclusion-level
constant. Constants in the supporting inequalities may depend only on
dimension; none is smuggled into a hypothesis.

The compact-support trap is avoided by the explicit `UnitField.inside`
field. Whole-space `hrep` does not need another support containment.
There is no claim about the full dual of L-infinity. The scalar L1
duality step uses bounded smooth test functions and approximation to
sign(u), not identification of (L-infinity)* with L1. Vector fields have
finite-dimensional real Euclidean targets, so no missing Banach-space
property is involved. No weakly convergent subsequence is inferred
from an L1 bound. Each assumption translates into standard BV language;
the long tuple is explicit notation for a derivative decomposition,
not an unproved assertion hidden behind a zero-argument Prop.

## Mechanical checks and scope

`mfg.py coherence` printed no mechanical warning for either audited note,
and no zero-argument Prop warning. I also inspected the exported local
statement closures: they contain `E`, `MemBV`, `variation`, `UnitField`
and its constructor/projection, `div`, `coordDeriv`, and proof terms of
the variation definition. There is no unexplained fixed Prop. The
command reported four unrelated repository problems: the generated
book text for `AG-Disk-Saddle`, `AG-Sector-Radial-Flow` and
`AG-Square-Nonuniqueness` differs from its notes, and `docs/ledger.csv`
is out of date. Its aggregate notice says 393 upstream declarations
have no note. Those notices are not failures of these statements, and
no generated record was changed.

The existing export reports passing challenge checks for all three
audited targets (the larger BVDifferentiability challenge has 5/5,
and BVDifferentiabilityLine has 1/1). Independently, textual comparison
of each public signature with its challenge, ignoring whitespace,
found exact agreement. This audit did not rerun a build or kernel replay;
those existing checks are evidence of the contract match, not a
substitute for the source comparison. No other system's comparison
and no seeded-test fixture was read.

## Form check

The completed comparison was checked with `mfg.py audit-form`; the verdict
and binder tables satisfy its required form. Only the two requested
comparison files were edited; no audit record or git write was made.
