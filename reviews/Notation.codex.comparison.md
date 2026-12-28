# Fidelity audit of Notation

## Premises reconstructed before reading the note and declarations

The ledger identifies Mathlib as source. Under the notation decision in
plan.md §14 this is a dictionary of upstream conventions. There is no
paper theorem, global domain, or common list of hypotheses. Read each
entry separately, universally in its admissible types and structures.

* For each number in the indicated carrier, distinguish finite values
  from each adjoined endpoint. A total conversion need only invert the
  inclusion on its image. For any proposition or predicate, distinguish
  an instance carrying a proof from existence of exactly one witness.
* Take arbitrary sets, endpoints, maps and indexed families. Membership
  in an image requires a preimage, intersection requires every index,
  and a product constrains each selected coordinate. Distinguish finite
  sums from limits over all finite subsets. Bounds and convergence
  cannot be presumed.
* For any subgroup and element, the coset must ignore representatives.
  For compatible scalar and additive structures take arbitrary maps,
  vectors and coordinates. Continuity and invertibility are separate
  requirements. Finite coordinates and the scalar field matter for
  Euclidean norms and inner products.
* For arbitrary filters, predicates, functions, points and subsets,
  eventual assertions hold on a filter member. Convergence tests every
  target neighborhood. Do not assume proper filters, unique limits,
  nonempty sets, positive radii or global order comparisons on a subset.
* For any measurable spaces, measure, set and predicate, distinguish
  raw measure from its real projection, restriction from normalization,
  and null exceptions from pointwise truth. Finiteness needs its own
  hypothesis. No theorem constants or uniform witnesses are expected.

## Binder inventory

The note has no joint signature. Rows are local to the entries, with
identical arguments shared across formulas. Conditional rows govern
only the indicated branch. There are no project-defined bundle fields.
The front matter has an empty sources list, so no citation in literature/
requires reconciliation. Source paths below are relative to the pinned
Mathlib tree under .lake/packages/mathlib/Mathlib.

| Binder or hypothesis | Classification |
|---|---|
| T arbitrary carrier for WithTop | source |
| t ∈ T included by some | source |
| R nonassociative semiring for identity | source |
| r ∈ R | source |
| R commutative semiring for star | source |
| StarRing R | source |
| c ∈ R | source |
| x real for Real.toEReal and ENNReal.ofReal | source |
| u extended real for toReal | source |
| v extended nonnegative real for toReal | source |
| w nonnegative real for toReal | source |
| L lattice | source |
| additive group on L | source |
| x ∈ L | source |
| p proposition | source |
| X arbitrary domain | source |
| P predicate on X | source |
| x candidate witness | source |
| P x | source |
| y competing witness | source |
| P y for uniqueness | source |
| S subset of X | source |
| preorder on X for intervals | source |
| a lower endpoint when present | source |
| b upper endpoint when present | source |
| x tested for membership | source |
| Y arbitrary codomain | source |
| f from X to Y | source |
| y tested in image or range | source |
| x preimage witness | source |
| x ∈ S for image | source |
| ι arbitrary index type | source |
| I subset of ι | source |
| Xᵢ coordinate type | source |
| Sᵢ coordinate set | source |
| x dependent function | source |
| i coordinate | source |
| i ∈ I for pi | source |
| zero in indicator codomain | source |
| family of subsets of X for iInter | source |
| partial order for Disjoint | source |
| least element | source |
| a first element | source |
| b second element | source |
| z common lower bound candidate | source |
| z ≤ a | source |
| z ≤ b | source |
| zero in each coordinate for single | source |
| i selected index | source |
| a value at i | source |
| j evaluation index | source |
| s finite subset | source |
| finite enumeration for univ | source |
| A additive commutative monoid for sums | source |
| f summand on ι | source |
| i element witnessing nonemptiness | source |
| order with sSup for iSup | source |
| order with sInf for iInf | source |
| f indexed family in that order | source |
| topology on A for tsum | source |
| summation filter L (unconditional by default) | source |
| s finite partial-sum index | source |
| a candidate limit in A | source |
| summability for sum branch | source |
| failure of summability for zero branch | source |
| Hausdorff A for uniqueness | source |
| real normed target for summable_norm_iff | source |
| finite dimension for that equivalence | source |
| G additive group | source |
| a generator | source |
| n integer | source |
| H additive subgroup of G | source |
| g element projected | source |
| normality of H for quotient group operations | source |
| commutativity of G as sufficient case | source |
| M additive monoid | source |
| N additive monoid | source |
| h additive homomorphism | source |
| G commutative additive group for AddCommGroup | source |
| R semiring | source |
| E module over R | source |
| F module over R | source |
| T linear map E to F | source |
| x ∈ E tested in kernel | source |
| e linear equivalence E to F | source |
| W submodule of E | source |
| w ∈ W for inclusion | source |
| K nontrivially normed field for automatic continuity | source |
| completeness of K | source |
| E topological vector space over K | source |
| F topological vector space over K | source |
| E Hausdorff | source |
| E finite-dimensional | source |
| m finite coordinate type | source |
| u vector on m | source |
| v vector on m | source |
| commutativity for same-scalar dotProductBilin | source |
| topological module structure on E | source |
| topological module structure on F | source |
| G topological module for composition | source |
| T continuous linear map E to F | source |
| S continuous linear map F to G | source |
| Eᵢ family of topological modules | source |
| i projection index | source |
| x product input | source |
| E real normed space for operator formulas | source |
| F real normed space | source |
| G real normed space | source |
| B curried continuous bilinear map | source |
| x ∈ E | source |
| y ∈ F | source |
| A real normed algebra | source |
| a left factor | source |
| b right factor | source |
| c real scalar | source |
| E commutative additive group with compatible norm and metric | source |
| K normed field | source |
| E seminormed additive commutative group for NormedSpace | source |
| module structure over K | source |
| scalar norm inequality for every scalar and vector | source |
| X uniform space | source |
| ℱ Cauchy filter for completeness | source |
| H real inner product space | source |
| x first vector | source |
| y second vector | source |
| d natural dimension | source |
| i ∈ Fin d | source |
| a real coordinate | source |
| p extended nonnegative exponent for WithLp | source |
| V underlying type | source |
| ℱ filter on X | source |
| 𝒢 filter on Y | source |
| U ∈ 𝒢 | source |
| P predicate for eventuality | source |
| g second function for eventual equality | source |
| preorder for atTop | source |
| a tail threshold | source |
| nonempty order for single-tail description | source |
| upward directedness for single-tail description | source |
| S base of principal filter | source |
| D conditionally complete lattice | source |
| u function into D | source |
| a eventual lower bound candidate | source |
| α domain for limUnder | source |
| ℱ filter on α | source |
| X nonempty for limUnder | source |
| X topological space | source |
| g from α to X | source |
| existence of a limit for convergence assertion | source |
| X Hausdorff for uniqueness | source |
| ℱ nonbottom for uniqueness | source |
| x specified limit for uniqueness | source |
| Y topological space | source |
| x neighborhood center or evaluation point | source |
| S subset for relative topology and set predicates | source |
| x ∈ S for ContinuousOn | source |
| f map between topological spaces | source |
| continuity proof for bundled map | source |
| uniform structure for total boundedness | source |
| bornology for boundedness | source |
| pseudometric for distance formulas | source |
| C real diameter bound witness | source |
| x ∈ S for diameter bound | source |
| y ∈ S for diameter bound | source |
| r real radius | source |
| y test point | source |
| S nonempty for distance infimum formula | source |
| S empty for fallback | source |
| countable dense subset witness for separability | source |
| X preordered domain | source |
| Y preordered codomain | source |
| f order comparison map | source |
| S comparison subset | source |
| x first point | source |
| y second point | source |
| x ∈ S in On variants | source |
| y ∈ S in On variants | source |
| x ≤ y in weak variants | source |
| x < y in strict variants | source |
| Ω sample type | source |
| measurable structure on Ω | source |
| target measurable space | source |
| f map of underlying types | source |
| measurable target set for preimage test | source |
| μ measure on Ω | source |
| S arbitrary subset of Ω | source |
| T measurable cover candidate | source |
| S ⊆ T | source |
| T measurable | source |
| A test set for restriction | source |
| A measurable in restrict_apply | source |
| S measurable in restrict_apply' | source |
| μ univ < ∞ for finite measure | source |
| Universe levels and implicit type parameters | typing |
| Decidable equality for single-coordinate functions | typing |
| Fintype data implementing the indicated finite types | typing |
| Identity scalar homomorphism in ordinary linear notation | typing |
| Default real star and canonical product and subspace structures | standing |

## Source against note, then note against Lean

**Scope.** The source is the upstream vocabulary itself under plan.md
§14. The generated block shows only the first type, Real. I used the
whole front-matter list. The opening qualification matters. Real
operators, finite real coordinates, ordinary linear maps and default
summation specialize more general declarations. None purports to
exhaust the possible instances.

**Numbers and logic.** Basic/Real/Basic.lean:36, Basic/NNReal/Defs.lean:60–67,
Basic/ENNReal/Basic.lean:104,230–233, Data/EReal/Basic.lean:35–42,228
and Data/ENat/Defs.lean:18 give the stated carriers. WithTop.some
distinguishes every old value from the new top. The nonnegative subtype
forgets its proof on inclusion. Real.toEReal uses both inclusions,
whereas ofReal first truncates below zero. The two projections back
kill exactly the indicated infinities in addition to finite zero.
Algebra/Ring/Hom/Defs.lean:548 needs no associativity, and
Algebra/Star/Basic.lean:344 uses commutativity to turn reversed
multiplication into ordinary multiplicativity. The standard real star
is trivial. The join formula for abs needs no order compatibility.
Fact stores evidence of its proposition. ExistsUnique demands a witness
and equality of every other satisfying element to it.

**Sets and finite operations.** Sets are predicates, univ always true,
and nonemptiness existential. Order/Interval/Set/Defs.lean gives lower
and upper tests respectively ≤/absent, absent/≤, </absent, </<, ≤/≤,
</≤ and ≤/< in note order. Equal endpoints in a preorder can admit
other equivalent points in Icc. No antisymmetry is assumed there.
Data/Set/Defs.lean:262 and Data/Set/Operations.lean:172,279 distinguish
image from range and constrain only coordinates in I. The empty
intersection is universal. Indicator vanishes outside S and single
vanishes off its index. Order/Disjoint.lean:48 concludes z ≤ ⊥,
equivalent here to equality. Finset uses a duplicate-free multiset
(Data/Finset/Defs.lean:75), hence membership, nonemptiness, enumeration
of the whole finite type and commutative sums ignore ordering.

**Extrema and sums.** Indexed extrema apply the set operations to the
range. Algebra/Order/Archimedean/Real/Basic.lean:170–205 confirms zero
for empty and appropriately unbounded real extrema. The naturals in ℝ
are unbounded above. Topology/Algebra/InfiniteSum/SummationFilter.lean:170
and Defs.lean:143–149 in that directory give the finite-subset filter
and the additive counterpart of tprod. The latter prefers a finite
support sum, then zero if it is a sum, then a chosen witness, with zero
on nonsummability. The note correctly says “a sum” before invoking
Hausdorff uniqueness. Neither constant ones nor alternating signs tend
to zero, so both real examples use the fallback.

I read the finiteness of the sum of norms in the Fidelity paragraph in
its usual mathematical sense, bounded finite subsums of nonnegative
terms, equivalently summability of the real norms. This is exactly the
left side of Analysis/Normed/Module/FiniteDimension.lean:605–607.
The alternating harmonic family fails that test. For clarity the phrase
could say “the family of norms is summable” explicitly. Comparing the
**real** tsum of the norms after coercion to an extended number with
infinity would be wrong even for constant ones, whose real tsum is zero.
The cited Summable equivalence and the example resolve the reading.

**Algebra.** Integer multiples form precisely the cyclic additive
subgroup. The additive version of GroupTheory/Coset/Defs.lean:66–71
identifies g and h iff −g + h belongs to H, precisely equality of
left cosets. Normality is needed for addition to descend, not for mk.
The bundled hom preserves zero and addition. AddCommGroup adds
commutativity to the group laws. Under identity scalars LinearMap
preserves addition and scaling, LinearEquiv supplies the inverse,
ker is the zero preimage closed under both operations, and forgetting
scalars preserves the additive map. Submodule.subtypeL uses the
subspace topology. Topology/Algebra/Module/FiniteDimension.lean:307
actually bundles an equivalence with inverse forgetting continuity.
Its forward action agrees with the note. LinearAlgebra/Matrix/ToLin.lean:144
curries the finite sum of ordered products with no conjugation.

**Operators.** In Topology/Algebra/Module/ContinuousLinearMap,
Basic.lean:366,456, PiProd.lean:139,143,234 and Restrict.lean:47
give identity, composition in the stated order, both binary and indexed
projections and inclusion. Continuity is part of the bundle.
Analysis/Normed/Operator/Bilinear.lean:188 and Mul.lean:39,187 give
argument exchange, left multiplication and scalar action with the
operator norm. Analysis/Normed/Module/Basic.lean:37–40 requires a
seminormed **commutative** additive group, implicit in the note's
module structure. The norm bound is universal. The metric in the
normed group is the norm of the difference. Completeness tests Cauchy
filters, including their properness. Analysis/InnerProductSpace/LinearMap.lean:164
is conjugate linear in the first input, linear over the reals.
PiL2.lean:114,305,317 in the same directory and Analysis/Normed/Lp/WithLp.lean:49
confirm the wrapper, single and projection. At (1,1) the Euclidean norm
is √2 and the ordinary function norm is 1. Dimension zero has a zero
vector and no coordinate index.

**Filters and topology.** Order/Filter/Defs.lean:147,280,296,421 gives
supersets, truth-set membership, pointwise eventual equality and the
map-filter inequality, hence the stated inverse-image test. In
Order/Filter/AtTopBot/Defs.lean:40 finite intersections of tails suffice.
Directedness gives a common upper threshold and nonemptiness handles
the empty intersection. Order/LiminfLimsup.lean:56–74 uses the dual
construction giving sSup of eventual lower bounds, with no assertion
that this supremum is attained. Topology/Defs/Filter.lean:139,186–192,264–269
gives the neighborhood infimum, relative pointwise test and epsilon
applied to limits of the mapped filter. Topology/Basic.lean:242–253
confirms the unspecified point on failure. The bottom filter tends to
every point, explaining the properness condition for uniqueness.
Topology/ContinuousOn.lean:105 confirms domain restriction. A jump
function restricted to a singleton is continuous there even at its jump.

Open and closed predicates, largest open subset, smallest closed
superset, and bundled continuous functions have their usual meanings.
Compactness uses cluster points of proper filters supported on the
set, with no separation requirement. Total boundedness requires finite
covers at every entourage (Topology/UniformSpace/Cauchy.lean:479).
A diameter bound is uniform over both points, unlike a finite cover
at every scale. Topology/MetricSpace/Pseudo/Defs.lean:369,420 uses
strict and weak radius tests respectively, so at radius zero the open
ball is empty and the closed one includes all zero-distance points.
HausdorffDistance.lean:462–476 in that directory converts the extended
infimum to real, giving zero for the empty set. Separability asks for
one countable dense set. Order/Monotone/Defs.lean:62–100 restricts
both arguments in each On form, reverses only the output for AntitoneOn
and uses strict comparisons on both sides for strict monotonicity.

**Measures.** The σ-algebra supplies membership and the preimage
criterion ranges over every measurable target set. In MeasureTheory/Measure,
MeasureSpaceDef.lean:102,167 gives the real projection and infimum
over measurable covers. Countable additivity concerns disjoint measurable
families. Restrict.lean:75,111 gives the two separate sufficient
conditions. On the note's indiscrete pair each singleton has only the
whole space as measurable cover. Restricting to one singleton still
gives total mass one, so the other has restricted outer measure one
despite empty intersection. The ae filter tests zero mass of the
complement. Typeclasses/Finite.lean:35 tests the whole space.
Infinite Lebesgue mass on ℝ projects to zero, which cannot certify
nullity.

## Definition verdicts and safeguards

* **Body — PASS.** The operations and predicates agree entry by entry
  in their stated settings, including the direction of each inequality.
* **Carrier and type — PASS.** The stated specializations preserve
  domains and codomains. In particular a real measure value is a number
  and restriction is again a measure.
* **Representatives — PASS.** The coset calculation above is invariant
  under replacement by an equivalent element. Finite sums respect
  permutation, subtype proofs are irrelevant, and WithLp changes the
  structure on a carrier without choosing representatives.
* **Characterization — PASS.** The tests above are equivalences or
  defining actions. The restriction rule on measurable test sets alone
  determines the measure. A choice-valued operation is described up to
  the guarantees actually available.
* **Choice and junk — PASS.** The limit and sum choices are accounted
  for above. Data/EReal/Inv.lean:341 gives zero even for an infinite
  numerator over zero. Basic/ENNReal/Inv.lean:88 requires a nonzero
  numerator for infinity, with zero times infinity giving zero otherwise.
  Real and nonnegative real inversion fix zero. No conclusion infers
  convergence, boundedness or finiteness from a totalized value.

**Vacuity and strength.** Real spaces, identity maps, the neighborhood
filter at zero, a finitely supported real family and a unit point mass
realize the principal settings. Empty sets and improper filters have
the stated boundary behavior. There is no challenge, weakened theorem
target, uniform constant or hidden witness obligation. The vector
settings are explicit. No derivative, integral, support, duality or
weak compactness claim is made. The glossary is readable with the
sum-of-norms clarification above.

**Mechanical checks.** mfg.py coherence reported no warning for Notation
and no closed proposition in its closure. Its two failures concern stale
book and status editions. Its upstream coverage count is project-wide.

Verdict: PASS

The dictionary matches the pinned declarations in the specified settings.
The examples distinguish the main fallback values from genuine limits,
finite measures and ordinary extrema.
