# Fidelity comparison: BD-Trace-Theorem

Auditor: codex. Date: 2026-12-10.

## Source premises recorded before reading the note, challenge or Lean

Source: `literature/papers/TemamStrang1980/TemamStrang1980.pdf`, Temam and
Strang, *Functions of Bounded Deformation*, Archive for Rational Mechanics
and Analysis 75 (1980), 7–21, printed pp. 9–12. The paper was read in the
main checkout's literature collection, absent from this worktree, and the
page images of pp. 9–10 were checked.

Section 1.1 fixes bounded open Ω in real N-space with C¹ boundary Γ, locally
on one side of Γ. BD consists of L¹ vector fields whose distributional
symmetric gradient components are finite measures. Theorem 1.1 asserts one
unique continuous linear surjection γ₀: BD(Ω) → L¹(Γ; Rᴺ), agreeing with
restriction for every u in BD that is continuous on the closure. For every
u in BD, every pair i,j and every scalar φ in C¹ of the closure, (1.6) gives
the Green identity with the actual outward unit normal and surface measure.
The operator is chosen for the domain, before u. Its bound depends only on
the domain (and fixed dimension/norm convention), not on u. The boundary
trace is an almost-everywhere class; changing interior representatives on a
Lebesgue null set must not change it. Surjectivity is part of the theorem;
linearity, boundedness, agreement with classical restriction, uniqueness and
the Green identity are separate substantive conclusions.


## Source against note; note against Lean

The core statement is Theorem 1.1: L¹ trace, a uniform BD bound,
surjectivity, agreement on BD fields continuous on the closure, and the
symmetrized Green formula with the correct sign and factor 1/2. The local
PDF's journal metadata agrees with `bibliography/proposed.bib:217`. R23 in
`pending_decisions.md:66`, logged in `docs/SPEC_CHANGES.md:776`, now supplies
the formerly omitted surjectivity and full continuous-on-closure agreement.
The challenge does contain both clauses.

`Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:56` matches
all five prose properties (integrability and the estimate are separate Lean
conjuncts). The test is compactly supported in ambient space, not necessarily
inside Ω: this is essential for a nonzero boundary term. On a bounded domain,
a cutoff equal to one near the closure converts a C¹ neighborhood test into
such a test. The usual C¹-up-to-boundary interpretation on a Lipschitz domain
also permits this via C¹ extension/approximation. The smaller looking test
class therefore does not lose the source Green identity. The different interior
test class used to define the derivative is examined separately below.

There are two disclosed extensions beyond the local paper: Lipschitz rather
than C¹ boundary, and strict rather than merely BD-norm continuity. Neither
is silently attributed here to Theorem 1.1. The note says the strict-continuity
attribution is to Anzellotti–Giaquinta (1980), which is absent from the available
literature collection. I could not verify that historical attribution against
the cited article; I do not count it as checked source evidence. Likewise the
absent Temam book is not evidence. The mathematical extensions are checked by
the independent argument below, within the concrete Euclidean/domain and
functional-analytic setting of `plan.md`, section 14. This is not a claim that
the original paper prints either extension.

As a supplementary primary-source check, Babadjian, *Traces of functions of
bounded deformation*, Theorem 3.2 and Proposition 3.4, explicitly establish the
Lipschitz trace and its strict continuity
([author preprint](https://arxiv.org/pdf/1308.5497)). This was consulted online,
not represented as a file in `literature/` or substituted for inspection of
Temam–Strang. Its historical observations are not needed for this verdict.
Adding the appropriate supplementary paper to the project's literature would
make the additional attribution directly checkable in a later audit; no such
file is added in this comparisons-only task.

## Binder and hypothesis table

Repeated universal binders in the six conjuncts are explicitly
identified by clause. The internal component/point binders below also apply
to the displayed formulas, rather than introducing further restrictions.

| Binder or hypothesis | Classification | Source correspondence / explanation |
|---|---|---|
| `n : ℕ` | standing | Ambient dimension N=n+1, including the one-dimensional endpoint. |
| `Ω : Set (E (n+1))` | standing | Fixed Euclidean domain from Section 1.1. |
| `hΩ : IsOpen Ω` | standing | Source Section 1.1. |
| `hb : Bornology.IsBounded Ω` | standing | Source Section 1.1. |
| `hL : HasLipschitzBoundary Ω` | ruled (plan.md, section 14) | Disclosed Euclidean domain generalization, justified by the proof below. |
| `ν : E (n+1) → E (n+1)` | source | Outward normal in (1.6), encoded by a measurable ambient representative. |
| `hν : IsOuterUnitNormal Ω ν` | standing | Geometric normal, characterized by the ordinary smooth divergence theorem; expanded below. |
| Trace witness `γ` | source | One trace selected for Ω, before any field is quantified. |
| Integrability-clause field `u` | source | Every BD field in Theorem 1.1. |
| Integrability-clause hypothesis `MemBD Ω u` | source | Domain of the trace. |
| Conclusion `Integrable (γ u) (boundaryMeasure Ω)` | source | The target L¹ boundary space. |
| Bound witness `C : ℝ≥0` | source | A finite uniform operator bound, (1.15). |
| Bound-clause field `u` | source | Every field after C is fixed. |
| Bound-clause hypothesis `MemBD Ω u` | source | Domain of the estimate. |
| Trace norm bound | source | (1.15), with the equivalent Frobenius BD norm. |
| Surjectivity-clause field `g` | source | Arbitrary L¹ boundary data in the word “onto,” p. 10. |
| `Integrable g (boundaryMeasure Ω)` | source | Exactly the source target space. |
| Surjectivity witness `u` | source | A preimage depending on g, as proved on p. 12. |
| Preimage membership `MemBD Ω u` | source | The preimage is in BD. |
| Equality `γ u =ᵐ[boundaryMeasure Ω] g` | source | Equality in the boundary L¹ space. |
| Agreement-clause field `u` | source | The fields in source (1.5). |
| Agreement-clause hypothesis `MemBD Ω u` | source | Source (1.5). |
| `ContinuousOn u (closure Ω)` | source | The full C⁰-of-the-closure condition in (1.5), as R23 requires. |
| Equality `γ u =ᵐ[boundaryMeasure Ω] u` | source | Classical restriction for those fields, interpreted as an L¹ class. |
| Green-clause field `u` | source | The arbitrary BD field in (1.6). |
| Green-clause measure family `ε` | source | Components of its symmetric distributional gradient. |
| `HasBDDerivative Ω u ε` | source | The derivative representation, expanded below; not an assumption of the boundary formula. |
| Green-clause scalar test `φ` | source | Test in (1.6). |
| `ContDiff ℝ 1 φ` | source | The C¹ requirement in (1.6). |
| `HasCompactSupport φ` | typing | Ambient encoding on a bounded domain; cutoffs lose no C¹ neighborhood tests. |
| Green-clause index `i` | source | Every coordinate in (1.6). |
| Green-clause index `j` | source | Every coordinate in (1.6). |
| Symmetrized Green identity | source | Half of (1.6), with the strain integral on the left. |
| Strict-convergence sequence `u` | ruled (plan.md, section 14) | Disclosed extension of the convergence setting; the collar argument below proves it. |
| Strict-convergence limit `v` | ruled (plan.md, section 14) | Arbitrary BD limit in that extension. |
| `∀ k, MemBD Ω (u k)` | source | BD is still the source function class. |
| `MemBD Ω v` | source | Same source function class for the limit. |
| `Tendsto` of the interior L¹ error to zero | ruled (plan.md, section 14) | First part of strict convergence, checked in the proof below. |
| `Tendsto` of total strain to the limit's total strain | ruled (plan.md, section 14) | Second part of strict convergence; prevents boundary concentration. |
| Boundary L¹ convergence conclusion | ruled (plan.md, section 14) | The stronger topology assertion is verified below, not assumed of the input bundle. |
| Sequence index `k` | typing | Natural sequence indexing. |
| `bdNorm` parameter `d` | typing | Reuses the already quantified dimension; no additional hypothesis. |
| `bdNorm` parameter `Ω` | typing | Reuses the already quantified domain; no additional hypothesis. |
| `bdNorm` parameter `u` | typing | Reuses the already quantified field; no additional hypothesis. |
| `MemBD` parameter `d` | typing | Reuses the already quantified dimension. |
| `MemBD` parameter `Ω` | typing | Reuses the already quantified domain. |
| `MemBD` parameter `u` | typing | Reuses the already quantified field. |
| `MemBD` conjunct `Integrable u (volume.restrict Ω)` | source | L¹ membership in Definition 1.1. |
| `MemBD` conjunct `deformationVariation Ω u < ⊤` | source | Finite strain measure in Definition 1.1, expressed by its dual variation. |
| Boundary point `x` | standing | Every point on the topological boundary, as in source (1.1). |
| Membership `x ∈ frontier Ω` | standing | Limits charts to boundary points. |
| Chart witness `c : LipschitzChart n` | ruled (plan.md, section 14) | Local Euclidean graph representation; Lipschitz extension justified below. |
| `LipschitzChart` parameter `n` | typing | Tangential dimension, one less than the ambient dimension. |
| `LipschitzChart.motion` | standing | Affine Euclidean isometry to normal/tangential coordinates; reflections cause no restriction. |
| `LipschitzChart.graph` | ruled (plan.md, section 14) | Real graph on tangential Euclidean space; a local graph has a global Lipschitz extension. |
| `LipschitzChart.lip` | typing | A finite nonnegative Lipschitz bound, selected per chart. |
| `LipschitzChart.radius` | typing | The neighborhood size, selected per chart. |
| `LipschitzChart.lipschitz` | ruled (plan.md, section 14) | Lipschitz regularity in place of C¹; see the proof sketch. |
| `LipschitzChart.radius_pos` | standing | A genuine neighborhood, not a zero-radius chart. |
| `LipschitzChart.Fits c Ω x` | standing | Exact local equality with the one-sided graph region in an open ball. |
| `Fits` parameter `n` | typing | Reuses the already quantified tangential dimension. |
| `Fits` parameter `c` | typing | Reuses the already quantified chart. |
| `Fits` parameter `Ω` | typing | Reuses the already quantified domain. |
| `Fits` parameter `x` | typing | Reuses the already quantified boundary point. |
| `graphRegion` parameter `E` | typing | Model-space carrier; the body is the strict epigraph inequality. |
| `graphRegion` parameter `φ` | typing | Graph function; the body is the strict epigraph inequality. |
| `graphRegion` parameter `x` | typing | Point in the model space; the body is the strict epigraph inequality. |
| `SymUnitTensorField` parameter `d` | typing | Ambient finite dimension; instantiated by the theorem. |
| `SymUnitTensorField` parameter `Ω` | typing | The same domain, not a second domain assumption. |
| Supremum binder `Φ : SymUnitTensorField d Ω` | standing | Dual characterization of the variation of a distribution. |
| `SymUnitTensorField.val` | typing | Real matrix component functions indexed by `Fin d`. |
| `SymUnitTensorField.smooth` | standing | Smooth distributional tests; every component is C∞. |
| `SymUnitTensorField.compact` | standing | Every component has compact support. |
| `SymUnitTensorField.inside` | standing | Each topological support is contained in Ω, hence genuinely compactly supported in Ω. |
| `SymUnitTensorField.symm` | source | Testing the symmetric gradient uses symmetric tensors. |
| `SymUnitTensorField.bound` | standing | Unit Frobenius ball in the dual norm; norm equivalence is checked below. |
| Component index `i` in test fields and finite sums | typing | The source's 1,…,N coordinates, indexed from zero. |
| Component index `j` in test fields and finite sums | typing | The source's 1,…,N coordinates, indexed from zero. |
| Points `x` in the test bounds and pairings | typing | All ambient points; integration is restricted to Ω. |
| `coordDeriv` parameter `d` | typing | Ambient dimension. |
| `coordDeriv` parameter `f` | typing | Smooth scalar component being differentiated. |
| `coordDeriv` parameter `i` | typing | Coordinate direction. |
| `coordDeriv` parameter `x` | typing | Integration point. |
| `HasBDDerivative` parameter `d` | typing | Same ambient dimension. |
| `HasBDDerivative` parameter `Ω` | typing | Same open domain. |
| `HasBDDerivative` parameter `u` | typing | Same field. |
| `HasBDDerivative` parameter `ε` | typing | Same family of signed measures. |
| Derivative conjunct `Integrable u (volume.restrict Ω)` | source | Definition 1.1. |
| Derivative conjunct `∀ i j, ε i j = ε j i` | source | Symmetric gradient components. |
| Derivative conjunct `∀ i j, (ε i j).variation univ < ⊤` | source | Finite strain measures; redundant finiteness of signed measures is harmless. |
| Derivative conjunct `∀ i j, (ε i j).variation Ωᶜ = 0` | typing | Canonical zero extension of measures from Ω; forbids arbitrary boundary mass. |
| Derivative test `φ : SmoothTest d Ω` | standing | Distributional test functions compactly supported in Ω. |
| Derivative identity index `i` | typing | Every strain component. |
| Derivative identity index `j` | typing | Every strain component. |
| Derivative conjunct `(ε i j).Integrable φ.val` | standing | Smooth compact tests are integrable against finite measures. |
| Interior integration-by-parts equality with minus sign | source | Definition (1.2) in distributions, not the theorem's boundary conclusion. |
| `SmoothTest` parameter `d` | typing | Ambient dimension. |
| `SmoothTest` parameter `Ω` | typing | Domain of distributional tests. |
| `SmoothTest.val` | typing | Scalar real test function. |
| `SmoothTest.smooth` | standing | C∞ distributional test regularity. |
| `SmoothTest.compact` | standing | Compact support. |
| `SmoothTest.inside` | standing | Topological support contained in Ω; essential to an interior derivative. |
| `IsOuterUnitNormal` parameter `n` | typing | Tangential dimension. |
| `IsOuterUnitNormal` parameter `Ω` | typing | Same bounded Lipschitz domain. |
| `IsOuterUnitNormal` parameter `ν` | typing | Same ambient representative of the normal. |
| Normal conjunct `Measurable ν` | standing | A Borel representative of the geometric normal can be chosen. |
| Normal conjunct `∀ᵐ x, ‖ν x‖ = 1` | source | Unit normal in (1.6). |
| Normal test field `φ` | standing | Arbitrary vector test in the ordinary divergence theorem. |
| Normal-test hypothesis `ContDiff ℝ 1 φ` | standing | C¹ test, not regularity of a BD field. |
| Normal-test hypothesis `HasCompactSupport φ` | standing | Compactly supported vector test. |
| Normal conjunct `Integrable (fun x => ⟪φ x,ν x⟫) (boundaryMeasure Ω)` | standing | Genuine boundary integral, with finite boundary measure and unit normal. |
| Normal conjunct `∫_Ω div φ = ∫_∂Ω φ·ν` | standing | Ordinary geometric Gauss–Green characterization, not the BD trace theorem. |
| `euclidDiv` binder `d` | typing | Ambient dimension. |
| `euclidDiv` binder `φ` | typing | C¹ vector test. |
| `euclidDiv` binder `x` | typing | Evaluation point. |
| `euclidDiv` binder `i` | typing | Summation index over coordinates. |
| `surfaceHausdorff` parameter `n` | standing | Normalized n-dimensional surface measure in ambient dimension n+1. |
| `boundaryMeasure` parameter `n` | typing | Tangential dimension of the surface measure. |
| `boundaryMeasure` parameter `Ω` | typing | Restricts that measure to the same topological boundary. |

## Definitions, junk values and representatives

The relevant bodies are in
`lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean:38`–83,
`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:24`–29, and, when used,
`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean:25`–65.

- **Bodies: PASS in the hypotheses of this target.** `coordDeriv` is the
  derivative in a Euclidean coordinate unit vector. In `deformationVariation`
  it is applied only to C∞ tests. Every derivative is bounded and compactly
  supported, so integrability of u makes every pairing a genuine integral.
  The test set is symmetric under Φ ↦ −Φ. Consequently the supremum of
  `ENNReal.ofReal` of the pairings equals the supremum of their absolute
  values: neither the sign nor clipping negative numbers loses information.
  The Frobenius bound controls both off-diagonal entries, as it should.
- **Carriers/types: PASS.** `E d` is real Euclidean d-space with its Euclidean
  norm, not a coordinate sup-norm replacement. The extended nonnegative
  variation accommodates infinity outside BD; the target excludes it wherever
  finiteness matters. Ambient functions and zero-extended measures represent
  functions and measures on Ω without imposing boundary conditions.
- **Independence of representatives: PASS.** All volume pairings and Lᵖ norms
  depend only on almost-everywhere classes on Ω. Values outside Ω play no
  role. No pointwise regularity of u is inferred from its arbitrary representative.
- **Characterization: PASS.** For integrable u the distributional strain acts
  on symmetric tests by minus the displayed pairing. Finiteness of this dual
  supremum gives a bounded functional on continuous symmetric tensor fields
  vanishing at the boundary; density and the finite-dimensional Riesz
  representation give exactly a finite symmetric matrix-valued Radon measure.
  Conversely that measure bounds all such pairings. Thus this is BD, not a
  smaller smooth class or a class defined by the conclusion. If V is its
  Frobenius variation and S is the sum of component variations used in (1.4),
  then V ≤ S ≤ d V by the pointwise inequalities between Frobenius and entrywise
  ℓ¹ norms of the polar matrix. This changes allowed domain/dimension constants,
  not the theorem. The test-space zero field exists even on the empty set.
- **Arbitrary choice: PASS.** These definitions contain no `Classical.choose`
  fallback. `noncomputable` supremum/integration is not selection of a convenient
  strain. Used outside its integrability hypotheses the totalized pairing could
  be junk; none of these targets makes that use. A fitting Lipschitz chart is
  only geometric data: its six fields do not assume a trace, compactness, or a
  Korn estimate. Exact local equality and positive radius prevent vacuous charts.


### Additional definition checks specific to the trace

`HasBDDerivative` (`Deformation.lean:73`) passes body, carrier, representative,
characterization and choice checks. Its sign is the distributional sign; its
finite signed component measures have no mass outside Ω, including the boundary.
They are determined by the interior tests. Finite total deformation is equivalent
to existence of such a family by the Riesz argument above. Thus the Green clause
really applies to every BD field, rather than only to an empty or artificially
restricted derivative class. The scalar signed/vector-measure integral reduces
to the ordinary signed integral here. Bounded compactly supported φ is integrable
against the finite strain, even when its support meets the boundary.

`surfaceHausdorff` and `boundaryMeasure`
(`lean/AnalysisBase/Spec/Sobolev/LipschitzTrace.lean:38`–44) pass the same five
checks. The coefficient is ωₙ/2ⁿ and the restriction is to `frontier Ω`.
This agrees with Definition 2.1, p. 81, of the local
`literature/books/foundations/EvansGariepy2015.pdf`, checked as a supporting
source for the convention. The coefficient is finite and positive; no zero
or infinite factor erases the boundary. At n=0 the zero-dimensional unit ball
has volume one and the boundary measure is counting measure. There is no
representative selection in either measure definition.

`IsOuterUnitNormal` (`lean/AnalysisBase/Spec/Domains/OuterNormal.lean:39`)
passes the five checks as a characterization on the stated domains. Its body
requires Borel measurability, unit length almost everywhere and the genuine
smooth divergence identity with integrability. A bounded Lipschitz set has
finite perimeter and its reduced boundary agrees up to surface null sets with
its topological boundary. The local Evans–Gariepy Theorem 5.16, p. 236, supplies
the ordinary Gauss–Green normal (its following remark includes Lipschitz open
sets). This explains why hν is satisfiable geometry, not the entire BD trace
claim smuggled into a bundle. Uniqueness follows by testing differences with
smooth vector fields. Outside the boundary, and on boundary null sets, the
Borel representative is immaterial; the predicate makes no arbitrary choice.

All interior integrands in the target are integrable because u is L¹ and the
C¹ compact test has bounded derivatives. All boundary integrands are integrable
because γu is L¹, ν has norm one almost everywhere, and φ is bounded. `fderiv`
is never applied to a nonsmooth BD field. Neither a junk zero derivative nor
a junk zero integral can make Green's identity true. Division is only by 2.

## Constants, nonvacuity, linearity and representatives

γ may depend on Ω and its presentation; C is fixed before u. Although ν is an
input, any two allowed ν agree surface-almost everywhere, so the resulting
trace classes are independent of that presentation too. A preimage of g may
depend on g. No linear right inverse is asserted: surjectivity alone is intended.
The dimension is fixed by the domain. C is finite because its type is `ℝ≥0`.

A ball and its usual outward normal give a nonempty example; u=0 is a BD field.
More concretely in dimension one take Ω=(0,1), normal −1 at 0 and +1 at 1,
and zero elsewhere. The ordinary fundamental theorem of calculus verifies hν.
The constant field u=1 has zero strain and trace one at both boundary points;
with φ(x)=x on a neighborhood of [0,1] and compact support, Green's formula
has nonzero boundary integral one, so γ≡0 cannot satisfy the target. Any two
prescribed endpoint values are realized by an affine field, verifying the
one-dimensional meaning of surjectivity. For empty Ω every relevant measure
vanishes and the theorem is correctly trivial.

The target does not separately assert linearity or uniqueness. These are
nevertheless consequences of what it states. Suppose t₁,t₂ are integrable
boundary candidates with the same Green identities. Their difference w obeys
w⊙ν=0 surface-almost everywhere: test each component against arbitrary scalar
C¹ compact tests and use uniqueness of finite signed Radon measures. The
pointwise identity

    |w⊙ν|² = (|w|² + (w·ν)²)/2 ≥ |w|²/2       when |ν|=1

implies w=0. This uses separation of measures by continuous tests, not a false
claim that pairing an arbitrary L¹ density is continuous in the L¹ norm of
the test. Applying this uniqueness argument to au+bv and the sum of the
identities for u and v proves γ(au+bv)=aγu+bγv almost everywhere. Distributional
strain and MemBD are linear here by their definitions. The estimate then
implies norm continuity. Similarly two interior representatives with the same
L¹ class have the same strain and therefore the same trace class. Thus the
ambient-function formulation defines exactly one continuous linear map on BD
classes. Uniqueness is properly only on those classes; off-boundary values
of γ and its values on non-BD inputs are immaterial and need not be unique.

This shows that omission of separate linearity/uniqueness conjuncts is not a
weak target. Agreement for all continuous-on-closure representatives, rather
than only globally smooth fields, is now explicit. Source surjectivity is also
explicit. No full nonsymmetric gradient is assumed to be a measure.


## Independent check of the Lipschitz generalization

The C¹-to-Lipschitz change is disclosed in the note and retains the concrete
Euclidean setting of `plan.md`, section 14. This use is the BD boundary theory
needed for plasticity. It is not justified by treating Lipschitz as synonymous
with C¹. Here is my proof sketch of the added setting.

On a Lipschitz graph patch, choose d linearly independent directions in a small
cone about the inward vertical direction. The graph remains a Lipschitz graph
in each of these directions, with a transverse angle bounded away from zero.
For a smooth w, differentiate w·ξ along ξ; its derivative is ξᵀEwξ, so one
never estimates the full gradient by the symmetric gradient. Integrating along
short segments and then over the graph, and using that these ξ span the target,
gives the localized trace estimate

    ‖γw‖_{L¹(∂Ω)} ≤ Aδ⁻¹ ‖w‖_{L¹(Uδ)} + A |Ew|(Uδ),

for small δ, with an interior boundary collar Uδ and constants depending only
on a finite set of domain charts. Partitions of unity add terms controlled by
‖w‖₁. Smooth approximation up to the boundary is obtained by shifting each
localized field a short distance inward and mollifying, then summing; the
cutoff derivative errors converge in L¹, giving strict approximation. For two
approximants the estimate bounds their boundary difference by their L¹
difference and the sum of their strain masses in Uδ. Weak convergence of
strains plus convergence of their total variations prevents mass escaping to
the boundary. Choose the collar first, with small limiting strain mass, and
then the approximation index. Boundary values are therefore Cauchy in L¹.
This constructs one trace from the whole smooth vector field, avoiding any
assumption that separately chosen directional traces are already consistent.
The smooth integration-by-parts identities pass to the limit. The usual BD
trace bound follows, as does bounded extension by zero to a fixed ball.


To spell out strict continuity rather than infer it from density alone, let
uₖ→v in L¹ and |Euₖ|(Ω)→|Ev|(Ω). Distributional convergence gives Euₖ→Ev
on smooth compact tests; bounded total masses extend this to weak convergence
against continuous tests vanishing at the boundary. Lower semicontinuity on
open sets and convergence of total masses show that, for any small η>0, a
compact interior region can be chosen with limsupₖ |Euₖ|(Ω outside that region)
≤η and |Ev| there ≤η. In particular their masses in a sufficiently small
boundary collar are uniformly small for large k. Apply the collar estimate to
uₖ−v, using |E(uₖ−v)| ≤ |Euₖ|+|Ev| there. First fix such a collar, then let
k→∞ in its δ⁻¹ L¹ term, then shrink the collar. The boundary norm tends to
zero. This is exactly the two `Tendsto` hypotheses and the concluding `Tendsto`
in the target. No convergence of the total variation of the difference is
assumed. Finiteness of the limiting variation ensures that ENNReal convergence
here is ordinary finite real convergence.

For surjectivity the same mechanism as the source's p. 12 works in Lipschitz
charts: extend arbitrary L¹ boundary data as a W¹,¹ field. One construction
approximates the data by smooth tangential data with summable L¹ errors and
interpolates between them in successively thinner normal layers, chosen so that
the sum of their tangential gradient costs is finite. The normal derivative
cost is bounded by the summable differences. A finite partition of unity patches
the extensions. The field is W¹,¹ and hence BD; its directional boundary limits
are the prescribed data. The trace constructed above has those limits and the
same Green identity, so uniqueness identifies its trace with the data. This
does not assume a bounded linear extension from L¹ boundary data.

The use of finite-dimensional vectors, of actual compact support inside Ω for
distributional tests, and of strong L¹ plus total-strain convergence avoids all
four traps listed in section 7. Boundedness in L¹ alone is never used to infer
weak compactness, and no identification of (L∞)* with L¹ occurs.


## Mechanical checks and audit boundary

`mfg.py coherence` reported 1097 notes, zero problems, and no warning about a
zero-argument Prop in any of these statement closures. It separately reported
426 upstream declarations without notes across the project; that inventory
warning is not a mathematical assumption. The target-specific upstream entries
are addressed below. The exported local closures were inspected as well as the
source files, so structure fields were not hidden by abbreviated signatures.

The target exists only in its challenge, with `sorry` as the target proof.
There is no production implementation of this declaration under `lean/`.
This is a fidelity verdict on the statement, not a claim of a checked proof.
No other auditor's comparison or seeded-test fixture was read. No audit record,
approval, or Git write was made. The only repository files changed are the four
requested comparisons. The completed comparison is checked with `mfg.py audit-form`.

The target-specific upstream inventory without notes contains `MeasureTheory.ae`,
`Real`, `ENNReal.ofNNReal`, `MeasureTheory.Measure`, `MeasureTheory.Integrable`,
`MeasureTheory.SignedMeasure`, `nhds`, `MeasureTheory.Measure.restrict`,
`Filter.EventuallyEq`, `ContDiff`, `NNReal`, `Bornology.IsBounded`, `Filter.atTop`,
`closure`, `Filter.Tendsto`, `MeasureTheory.integral`, `ENat`, `ENNReal`,
`ContinuousOn`, `IsOpen`, `ContinuousLinearMap.lsmul`,
`MeasureTheory.VectorMeasure.integral`, `HasCompactSupport`,
`MeasureTheory.eLpNorm`, `WithTop`, and `Set`. These are the types, convergence,
integral/measure and regularity operations inspected above. `lsmul` is the
scalar action used in integration, not an additional operator hypothesis.
The signed/vector integral's integrability was checked explicitly. No listed
item introduces a fixed unproved proposition or an assumption of the trace result.

Verdict: PASS

The note and Lean agree with the full core conclusions of Theorem 1.1 after
R23. Linearity, class invariance and uniqueness follow from the included Green
identity. The stated Lipschitz and strict-topology extensions pass the explicit
proof checks above. The historical Anzellotti–Giaquinta attribution remains
unverified locally and is not used as evidence for those checks.
