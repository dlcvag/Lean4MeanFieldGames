# Fidelity audit by codex

## Source reconstruction (written before opening the note or Lean)

Source checked in the shared checkout's `literature/books/foundations/EvansGariepy2015.pdf`,
revised edition, bibliography key `evansgariepy2015`. The worktree has no local
literature directory. The book's introductory Warnings distinguish summability
(finite absolute integral) from its broader word integrability, and keep actual
functions rather than identifying almost-everywhere equal representatives.
All almost-everywhere statements below concern Lebesgue measure unless specified.

Theorem 1.38 and Definition 1.30, pp. 59–63: for every real linear
functional L:C_c(R^n;R^m) to R, assume for each compact K a finite bound on
L(f) for all tests supported in K with |f|<=1. Sign symmetry makes this equivalent
to an absolute bound. The bound may depend on K and L, not on the individual
unit test. There exist a positive Radon measure mu and a mu-measurable vector
field sigma with norm one mu-a.e. and L(f)=integral f dot sigma dmu for every
compactly supported continuous test. Mu may have infinite total mass. Definition
1.30 characterizes mu on opens by the supremum over unit tests supported there;
this also implies uniqueness of mu and of sigma mu-a.e.

For possible abstract-domain comparison, also checked
`literature/books/foundations/Folland1999.txt`, pp. 211–213 (Theorem 7.2),
and p. 223 (Theorem 7.17), bibliography key `FollandRealAnalysis`.
The former represents positive linear functionals on C_c(X) for locally compact
Hausdorff X by unique Radon measures; the latter represents bounded functionals
on C_0(X) by finite regular measures. Neither directly prints a local vector-valued
version; one must justify any such extension and finite-dimensional target.

## Verdict and source-to-note comparison

Verdict: PASS

The Euclidean statement includes exactly the local boundedness and the full
polar representation of Theorem 1.38, p. 59, plus the open-set characterization
in Definition 1.30. The note correctly distinguishes its locally compact extension
and uniqueness assertion from the printed theorem. It identifies an actual use:
Riesz on the open subspace U in the proof of the BV structure theorem, p. 195.
The additional generality is permitted by `plan.md` section 14 and is justified
independently below. Folland is a supplementary cross-check of the abstract
measure-theory setting, not a claim that Evans–Gariepy prints this extension.

The note's real local bound is allowed to depend on the compact support set;
it has not been replaced by global operator boundedness. Therefore functionals
such as f ↦ integral f dx, whose representing measure has infinite total mass,
are covered. Norm one is asserted only μ-a.e.; uniqueness of σ is correspondingly
a.e., not pointwise. The formula for every open set includes infinite mass.

## Note-to-Lean comparison and binders

Read `lean/AnalysisBase/FunctionalAnalysis/LocalVectorRiesz.lean:157`, :214, :232,
and `Challenges/AnalysisBase/FunctionalAnalysis/LocalVectorRiesz.lean:44`, :62, :76.
All three production signatures and challenge signatures agree after whitespace
normalization. The target dimension is finite and independent of the domain
dimension. For uniqueness the local bound is not assumed; it follows from the
representation and compact finiteness. The note correctly states this.

### `riesz_representation_radon`

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`: Euclidean domain dimension | standing |
| `m : ℕ`: finite Euclidean target dimension | standing |
| Real Euclidean norms, inner products and Borel structures | standing |
| `L`: arbitrary real linear functional on compactly supported continuous vector fields | source |
| `hL`: bounded above on unit tests with each fixed compact support | source |
| `hL.K`: every compact localization set | source |
| `hL.IsCompact K` | source |
| `hL.C : ℝ`: an existential bound depending on K and L | source |
| `hL.f : C_c`: every compactly supported continuous test | source |
| `hL.x`: every point in the norm bound | source |
| `hL.norm(f(x)) ≤ 1` | source |
| `hL.tsupport f ⊆ K` | source |
| `hL.L(f) ≤ C` | source |
| Existential `μ`: positive representing measure | source |
| Existential `σ`: vector polar density | source |
| Conclusion `μ.Regular` | source |
| Conclusion `AEStronglyMeasurable σ μ` | source |
| Conclusion `x`: μ-a.e. point | source |
| Conclusion norm(σ(x))=1 μ-a.e. | source |
| Conclusion `f : C_c`: every representation test | source |
| Conclusion integrability of f dot σ | source |
| Conclusion L(f)=integral f dot σ | source |
| Conclusion `V`: every open set | source |
| Conclusion `IsOpen V` | source |
| Supremum binder `g : C_c`: each competing test | source |
| Supremum subtype field: norm bound at most one | source |
| Supremum norm-bound binder `x`: every point | source |
| Supremum subtype field: topological support contained in V | source |
| Conclusion μ(V)=sup of ENNReal.ofReal(L(g)) | source |

### `riesz_representation_radon_locallyCompact`

| Binder or hypothesis | Classification |
|---|---|
| `X : Type*`: domain of the locally compact extension | ruled (plan.md, section 14, functional analysis) |
| `TopologicalSpace X`: topology on that domain | ruled (plan.md, section 14, functional analysis) |
| `T2Space X`: Hausdorff domain | ruled (plan.md, section 14, functional analysis) |
| `LocallyCompactSpace X`: locally compact domain | ruled (plan.md, section 14, functional analysis) |
| `SecondCountableTopology X`: countable base | ruled (plan.md, section 14, functional analysis) |
| `MeasurableSpace X`: measurable-space carrier | typing |
| `BorelSpace X`: measurable sets are exactly the Borel sigma-algebra | standing |
| `m : ℕ`: finite Euclidean target dimension | standing |
| `L`: arbitrary real linear functional on compactly supported continuous vector fields | source |
| `hL`: bounded above on unit tests with each fixed compact support | source |
| `hL.K`: every compact localization set | source |
| `hL.IsCompact K` | source |
| `hL.C : ℝ`: an existential bound depending on K and L | source |
| `hL.f : C_c`: every compactly supported continuous test | source |
| `hL.x`: every point in the norm bound | source |
| `hL.norm(f(x)) ≤ 1` | source |
| `hL.tsupport f ⊆ K` | source |
| `hL.L(f) ≤ C` | source |
| Existential `μ`: positive representing measure | source |
| Existential `σ`: vector polar density | source |
| Conclusion `μ.Regular` | source |
| Conclusion `AEStronglyMeasurable σ μ` | source |
| Conclusion `x`: μ-a.e. point | source |
| Conclusion norm(σ(x))=1 μ-a.e. | source |
| Conclusion `f : C_c`: every representation test | source |
| Conclusion integrability of f dot σ | source |
| Conclusion L(f)=integral f dot σ | source |
| Conclusion `V`: every open set | source |
| Conclusion `IsOpen V` | source |
| Supremum binder `g : C_c`: each competing test | source |
| Supremum subtype field: norm bound at most one | source |
| Supremum norm-bound binder `x`: every point | source |
| Supremum subtype field: topological support contained in V | source |
| Conclusion μ(V)=sup of ENNReal.ofReal(L(g)) | source |

### `riesz_representation_unique`

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`: Euclidean domain dimension | standing |
| `m : ℕ`: finite Euclidean target dimension | standing |
| `L`: fixed real linear functional | source |
| `μ`: first representing measure | source |
| `μ′`: second representing measure | source |
| `σ`: first polar field | source |
| `σ′`: second polar field | source |
| `IsFiniteMeasureOnCompacts μ`: first measure compact finiteness | source |
| `IsFiniteMeasureOnCompacts μ′`: second measure compact finiteness | source |
| `hσ`: first polar field a.e. strongly measurable | source |
| `hσ1`: norm one μ-a.e. | source |
| `hσ1.x`: μ-a.e. point | source |
| `hL`: first representation identity | source |
| `hL.f : C_c`: every test | source |
| `hσ′`: second polar field a.e. strongly measurable | source |
| `hσ1′`: norm one μ′-a.e. | source |
| `hσ1′.x`: μ′-a.e. point | source |
| `hL′`: second representation identity | source |
| `hL′.f : C_c`: every test | source |
| Conclusion `x`: μ-a.e. point of equality σ(x)=σ′(x) | source |


### Bundle fields and interpretation

There is no project-defined structure in these theorem signatures: the notation
for Euclidean space is local syntax, and C_c, linear maps, measures and regularity
are Mathlib types. For completeness their mathematically relevant data and
hypotheses, including the supremum subtype, are exposed here as well.

| Binder or hypothesis | Classification |
|---|---|
| `C_c.toFun`: test field | source |
| `C_c` continuity field | source |
| `C_c` compact-support field | source |
| `LinearMap.toFun`: scalar-valued functional | source |
| `LinearMap.map_add`: additivity | source |
| `LinearMap.map_smul`: real homogeneity | source |
| `Regular` compact-finiteness field | source |
| `Regular` outer-regularity field on Borel sets | source |
| `Regular.innerRegular`: compact inner approximation of open sets | source |
| Compact-finiteness field binder `K`: every set | source |
| Compact-finiteness field premise `IsCompact K` | source |
| Outer-regularity binder: every Borel set A | source |
| Outer-regularity premise: A measurable | source |
| Outer-regularity binder: each upper approximation tolerance | source |
| Inner-regularity binder: every open set V | source |
| Inner-regularity premise: V open | source |
| Inherited coercions and algebraic/topological structure on the finite real Euclidean target | typing |


## Independent proof sketch of the extension and uniqueness

Let X be locally compact, Hausdorff and second countable. It is sigma-compact.
For nonnegative a in C_c(X), define

    λ(a) = sup { L(v) : v in C_c(X;R^m), norm(v) <= a }.

The local bound makes this finite; sign symmetry bounds absolute values as well.
Homogeneity is immediate. For additivity, split a field dominated by a+b into
v_a=a v/(a+b) and v_b=b v/(a+b), setting them to zero where a+b=0. The norm
bounds by a,b ensure continuity at those zeros. The reverse inequality follows
by adding near-maximizers. Positive scalar Riesz then gives a regular locally
finite measure μ with λ(a)=integral a dμ. In particular
abs(L(v)) <= integral norm(v) dμ. Compact exhaustion makes μ sigma-finite.

For each of the finitely many target coordinates, extend the scalar functional
on C_c(X) to L1(μ), and represent it by a bounded measurable coordinate σ_i using
(L1)*=Linfinity. Combine the coordinates to obtain σ. The representation and
norm bound imply norm(σ)<=1 a.e., by density of compactly supported continuous
fields in L1 on finite-measure localizations. The defining equality for λ forces
the reverse inequality: for nonnegative a in C_c(X),
integral a dμ=λ(a)<=integral a norm(σ) dμ. Hence norm(σ)=1 a.e.
The same approximation, with compact cutoffs inside any open V, identifies μ(V)
with the unit-test supremum, by inner regularity. Thus every conclusion of the
abstract statement is true under precisely its announced hypotheses.

For two Euclidean polar representations, the same unit-test supremum recovers
each measure on every open set. Compact-finite Borel measures on Euclidean space
are regular, so equality on opens determines the measures. Componentwise testing
then identifies σ and σ′ a.e. One can equivalently localize to relatively compact
opens and use uniqueness of signed Radon measures. This explains uniqueness
without assuming regularity or a local bound as new hypotheses: both follow
from the stated Euclidean compact-finite representations. These sketches also
justify the implicit uniqueness behind the source's phrase variation measure.

## Definition checks and junk values

- Body: PASS. The supremum uses ENNReal.ofReal, but zero is an admissible test,
  and negation is admissible whenever a test is; clipping negative L-values cannot
  change the source's nonnegative supremum. The one-sided bound similarly controls
  absolute values by applying it to -f.
- Carrier/type: PASS. The target is R^m with a Euclidean inner product, avoiding
  unsupported vector-valued Riesz assertions for arbitrary Banach spaces. Borel
  measures encode the source's outer-measure convention. Mathlib Regular includes
  compact finiteness, outer regularity and compact inner approximation on opens,
  checked in `Mathlib/MeasureTheory/Measure/Regular.lean:317`. On Euclidean space
  this matches the source's Radon definition (Definition 1.9(iii), p. 9).
- Representative independence: PASS. Changing σ μ-a.e. preserves all integrals,
  norm-one assertions and its uniqueness class. Continuous tests are actual maps;
  no quotient with incompatible point values is present.
- Characterization: PASS. All compactly supported continuous vector tests and
  all open sets are quantified. The result gives the full vector representation
  and its variation, not just coordinate moments or a finite-measure special case.
- Arbitrary choice/junk: PASS. Existence quantifies μ and σ; no chosen zero
  derivative or density is used to define the result. Norm-one and compact
  finiteness make f dot σ integrable for every C_c test. Existence states this
  explicitly; uniqueness derives it from the assumptions. Thus the uniqueness
  equalities cannot be satisfied merely by nonintegrable Bochner integrals being
  assigned zero. Any representative choices in the proof affect only null sets.

C_c means compact topological support in X; for the application X=U an open
subspace, such a support is compact **inside U**. The supremum explicitly asks
that topological support lie in V. This is not compact support with respect to
a restricted measure. No inference of weak sequential compactness from an L1
bound is made, and the duality used is (L1)*=Linfinity under sigma-finiteness,
not the false reverse identification (Linfinity)*=L1.

## Quantifier dependencies, edge cases and witnesses

C_K depends on L and K and is uniform over the unit tests supported there.
The representation pair depends on L and the fixed spaces; it is chosen once,
**before** the universal tests and open sets. Uniqueness determines μ exactly
and σ modulo μ-null changes; no dependence on a particular test is allowed.
There is no dimension-free quantitative bound being silently claimed.

L=0 has μ=0, σ=0. On X=R with target R, L(f)=integral f dx has μ=volume and
σ=1, showing nonzero functionals and infinite total mass really are included.
An evaluation functional in a fixed target direction is represented by a Dirac
measure and its unit polar direction. If m=0, every test and functional is zero;
unit norm in the zero space forces μ=0, consistent with the supremum formula.
If n=0, the domain is a point and this is ordinary finite-dimensional linear
functional representation; no positive-dimension assumption is needed.

The hypotheses are standard, readable functional analysis and serve the stated
open-domain application. The source citation and the declared departures are
accurate. No weak substitute, excess hypothesis or omitted endpoint was found.

## Mechanical checks

`mfg.py coherence` completed: 1654 notes, 0 problems. Its sole general notice
was 383 upstream declarations without notes. It printed no closed-Prop or
statement-specific warning for these declarations. The statement has no opaque
project bundle capable of hiding a fixed assertion. A whitespace-normalized
comparison verifies all three production/challenge signatures. This audit does
not claim a fresh build, kernel replay or challenge-check receipt. I read no
other system's comparison and no seeded expected verdict.
Form validation: `mfg.py audit-form` (run after completing this comparison).
