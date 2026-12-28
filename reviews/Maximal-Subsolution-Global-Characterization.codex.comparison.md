# Fidelity comparison: Maximal Subsolution Global Characterization

## Source premises reconstructed before reading the note or Lean

The source is Tran (2021), `literature/books/Tran2021/chapter2-HJ.tex`,
Section 2.6, especially lines 1464–1491, 1526–1543, and 1621–1629.
The section fixes a Hamiltonian H on Euclidean position and momentum space.
For every R > 0 it is bounded and uniformly continuous on
R^n × B(0,R); for every position x its momentum slice is convex; and
inf_x H(x,p) tends to +infinity as |p| tends to infinity. These assumptions
are uniform in x. The dimension is a positive finite Euclidean dimension.

The scalar level mu is real. The source defines mu_* as the infimum of
levels admitting a globally Lipschitz viscosity subsolution on the
punctured space, normalized by u(0) = 0, and then fixes mu >= mu_*.
Definition 2.38 takes the pointwise supremum of all such normalized
punctured subsolutions. Remark 2.40 asserts that every such subsolution
extends as a subsolution across the vertex, and that every global
Lipschitz subsolution v yields a normalized punctured one v - v(0).
Corollary 2.41 equates the two suprema for every x and says that the
resulting function is a global viscosity subsolution. Definition 2.44
allows an arbitrary fixed vertex y and uses v(x) - v(y); both x and y
range over the whole Euclidean space. No special value of a subsolution
at the vertex is imposed before normalization.

The source uses continuous viscosity subsolutions: every point x in
the domain and every Frechet supergradient p at x must satisfy
H(x,p) <= mu. Globally Lipschitz functions supply the continuity.
The constants bounding the family may depend on H and mu, but not on
the chosen subsolution, evaluation point, or vertex. The real supremum
requires a nonempty family and finite pointwise upper bounds; these are
mathematical obligations, not conventions assigning a value to an empty
or unbounded family.

## Verdict and comparison

Verdict: PASS

All four claims in the Statement match their Lean signatures. The equality
compares the actual two families; the removability theorem proves the
nontrivial direction rather than assuming it. The finiteness and global
subsolution claims correctly dispense with convexity. The stronger
generality is justified below. This verdict concerns the four specified
declarations and does not assert the missing punctured supersolution theorem.

The citation key is present in `bibliography/mfgv10_nn.bib:16356`.
The cited source passages contain the claimed results. The misprint list
`paper_registry/misprints/Tran2021.md` has no correction changing these
passages; its duplicated metric labels do not affect their mathematics.

The source's vertex is initially zero; Definition 2.44 and Theorem 2.45(i)
explicitly allow any vertex. Alternatively translate the spatial coordinate
and use H_y(z,p) = H(z+y,p), which preserves all standing assumptions.
The note correctly isolates positive dimension and convexity in items 3–4.
The empty-family convention is expressly in its Statement, so its all-level
equality is meaningful even when no subsolution exists. Boundedness in item 1
does not assert nonemptiness; item 2 supplies nonemptiness by admissibility.

The source uses mu >= mu_*, whereas item 2 uses admissibility. This is
mathematically equivalent under the source assumptions, including at the
endpoint: the admissible set is nonempty (a constant subsolution at a high
enough level), bounded below by a global lower bound for H, and upward
closed. For levels mu_k in that set tending to its infimum, choose
subsolutions v_k and subtract v_k(0). After discarding finitely many terms,
coercivity gives one Lipschitz constant at level mu_*+1, uniform in k.
These normalized functions are uniformly bounded on every compact ball.
Arzela–Ascoli and a diagonal subsequence give a locally uniform Lipschitz
limit. Continuity of H and the viscosity test stability argument give a
subsolution at mu_*. Thus the endpoint is attained. Positive-dimensional
removability identifies the source's pointed admissible set with the global
one used here. This is an audit proof sketch, not a claim that the four
audited Lean targets formalize the critical-level equivalence themselves.

## Binder and hypothesis table

In the tables, A is `metricSubsolution_eq_sSup_punctured`
(`lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean:257`), B is
`isStaticViscositySubsolution_of_punctured` (line 185), C is
`metricSubsolution_bddAbove` (line 239), and D is
`metricSubsolution_isStaticViscositySubsolution` (line 354).
Their challenge counterparts are at
`Challenges/PDEBase/HamiltonJacobi/MetricSubsolutions.lean:92`, 68, 81, and 105.
E denotes exactly `EuclideanSpace ℝ (Fin n)`.

| Binder or hypothesis | Classification |
|---|---|
| A: implicit n : Nat, finite Euclidean dimension | standing |
| A: hn : 0 < n, nonempty positive-dimensional ambient space | standing |
| A: implicit H : E → E → Real | source |
| A: implicit mu : Real; equality extended to all levels | ruled (plan.md section 14, setting; set-equality proof below) |
| A: hH : IsCoerciveStaticHamiltonian H | standing |
| A: hH_conv, convexity of the momentum slice at every position | standing |
| A: x : E, evaluation point | source |
| A: y : E, arbitrary vertex | source |
| B: implicit n : Nat | standing |
| B: hn : 0 < n | standing |
| B: implicit K : NNReal, a Lipschitz bound for the given u | source |
| B: implicit H : E → E → Real | source |
| B: implicit mu : Real, arbitrary level for removability | ruled (plan.md section 14, setting; removability proof below) |
| B: hH : IsCoerciveStaticHamiltonian H | standing |
| B: hH_conv, convexity in momentum at every position | standing |
| B: implicit y : E | source |
| B: implicit u : E → Real | source |
| B: hu : LipschitzWith K u | source |
| B: hu_sub, viscosity subsolution on E minus {y} | source |
| C: implicit n : Nat, including n = 0 | ruled (plan.md section 14, setting; zero-dimensional case below) |
| C: implicit H : E → E → Real | source |
| C: implicit mu : Real, including inadmissible levels | ruled (plan.md section 14, setting; common-bound proof below) |
| C: hH : IsCoerciveStaticHamiltonian H | standing |
| C: x : E | source |
| C: y : E | source |
| D: implicit n : Nat, including n = 0 | ruled (plan.md section 14, setting; zero-dimensional case below) |
| D: implicit H : E → E → Real | source |
| D: implicit mu : Real | source |
| D: hH : IsCoerciveStaticHamiltonian H | standing |
| D: hmu, existence of a global Lipschitz subsolution at mu | source |
| D: y : E | source |

The following expands every field of the project-defined bundle and the
logical hypotheses inside the other project definitions. These expansions
are shared across the occurrences in A–D, not additional assumptions.

| Binder or hypothesis | Classification |
|---|---|
| hH.bdd_ball: bounded image of H on E × B(0,R) | standing |
| hH.bdd_ball: every real R | standing |
| hH.bdd_ball: R > 0 | standing |
| hH.uc_ball: uniform continuity of H on E × B(0,R) | standing |
| hH.uc_ball: every real R | standing |
| hH.uc_ball: R > 0 | standing |
| hH.coercive: infimum over x tends to +infinity as momentum leaves bounded sets | standing |
| hH.coercive: p : E, the momentum in that limit | standing |
| hH.coercive: x : E, universally indexed spatial infimum | standing |
| hH_conv: position x : E | standing |
| Family member v : E → Real in globalLipschitzSubsolutions | source |
| Existential K : NNReal for v | source |
| LipschitzWith K v | source |
| Global viscosity subsolution condition on v | source |
| hmu: existential member v of this whole family | source |
| A right-hand family member u : E → Real | source |
| A right-hand existential K : NNReal | source |
| A right-hand LipschitzWith K u | source |
| A right-hand u y = 0 | source |
| A right-hand punctured viscosity subsolution condition | source |
| IsStaticViscositySubsolution: each z in the specified open domain | source |
| IsStaticViscositySubsolution: each p : E | source |
| Its hypothesis p belongs to the relative Frechet superdifferential | source |
| Its test inequality H(z,p) - mu <= 0 | source |
| frechetSuperdiffWithin: epsilon : Real | source |
| frechetSuperdiffWithin: epsilon > 0 | source |
| frechetSuperdiffWithin: nearby point w within the specified domain | source |
| Its first-order upper bound with error epsilon times norm(w-z) | source |
| The ignored scalar argument in F(z,r,p) = H(z,p)-mu | typing |
| Euclidean norm, metric, inner product, and real scalar instances | typing |

There is no hidden assumption in `IsCoerciveStaticHamiltonian`: its three
fields are exactly those at
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:111`; convexity is
separate. In particular boundedness is in both x and bounded p, not merely
boundedness of each individual momentum slice.

## Note against Lean, proof sketches, and dependencies of witnesses

For B, a Lipschitz u is differentiable almost everywhere. Since n > 0,
the deleted singleton is Lebesgue null. At differentiability points away
from y, its gradient passes the punctured viscosity test. Hence
H(x,Du(x)) <= mu almost everywhere on all of E. Convexity and uniform
continuity on bounded momentum sets give the converse from an almost
everywhere subsolution to a viscosity subsolution, for example by
mollification and stability. This proof does not require level
admissibility or u(y) = 0. The Lean proof at line 185 follows precisely
this argument and establishes differentiability before using the gradient.

For C, coercivity supplies a number C_mu depending only on H and mu
(and its Euclidean dimension), bounding all momenta in the mu-sublevel.
Every family member then has Lipschitz constant C_mu. Consequently
v(x)-v(y) <= C_mu dist(x,y). This is a genuine common upper bound even
when the family is empty; there is no chosen v in the bound. The witness
for `BddAbove` may depend on x and y as well as H and mu, exactly as the
statement allows. No convexity is used. If n = 0, every difference is
zero, so boundedness holds directly.

For A, global v yields the punctured normalized subsolution v-v(y);
subtracting a constant preserves all supergradients. Conversely B makes
any normalized punctured u global, and u(x)-u(y)=u(x). The two sets of
real values are equal before taking `sSup`; this is also how the Lean
proof proceeds. Thus no nonempty-set or upper-bound hypothesis is hidden
in this equality. Both sets may be empty at the same level, in which
case the note explicitly adopts Lean's zero value on both sides.

For D, normalize every family member at y. They retain the subsolution
property, are equi-Lipschitz, and have a finite pointwise supremum by C.
Admissibility makes the family nonempty. Its supremum is Lipschitz,
hence continuous. The standard stability of a continuous supremum of
subsolutions for continuous H gives the assertion. The proof at line 354
supplies all these hypotheses to
`isStaticViscositySubsolution_sSup`; none is assumed circularly. Convexity
is unnecessary. In dimension zero, admissibility says H(0,0) <= mu,
the normalized supremum is zero, and that same inequality is its sole
viscosity test. These generalizations stay in concrete Euclidean spaces
and serve the same metric construction, as required by plan.md section 14.

A, B, and D introduce no existential conclusion or arbitrary witness.
The output function is fixed by H, mu, and y. In particular, D does not
allow a different maximal function to be chosen for different test points.

## Definitions, vacuity, and known traps

The defining bodies in
`lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:38` and line 59
use actual globally Lipschitz functions and the supremum of their
normalized values. Their carrier is ordinary pointwise functions, not
almost-everywhere equivalence classes; representative independence is
therefore immediate. The characterization is established by A, not
merely compatibility with some examples. No `Classical.choose` changes
the definition. The noncomputable supremum is uniquely determined on
the nonempty bounded domain used in D. The totalized empty value used
by A outside that domain is disclosed in the Statement.

The viscosity predicate itself contains only supergradient tests, not
continuity. This follows the recorded R13 convention in
`docs/SPEC_CHANGES.md:511`. Here continuity is supplied by each explicit
Lipschitz condition or by the proved equi-Lipschitz supremum. Both the
whole space and its puncture are open, so relative and ambient
superdifferentials coincide. There is no boundary extension or
representative issue. The coercivity field's real infimum is genuine:
for fixed p choose R > norm(p); bdd_ball bounds every H(x,p) below,
and the spatial type has the origin as an inhabitant.

Nonvacuity: take n = 1, H(x,p) = norm(p), mu = 1, and v = 0.
All three hH fields and convexity hold, v is a global Lipschitz
subsolution, and the metric function is norm(x-y). For B one can use
u = 0, K = 0 at any y. The dimension requirement in A and B is necessary:
in dimension zero with H(0,0) = 1 and mu = 0 the punctured domain is
empty, but the global zero-supergradient test fails. The theorem
correctly excludes that counterexample.

There are no integrals or divisions in the four conclusions. The
almost-everywhere proof of B applies the derivative only at verified
differentiability points, so its gradient cannot use a zero fallback to
prove an inequality. Coercivity prevents unbounded-supremum junk here.
The compact-support, L-infinity duality, vector-target, and weak-L1
compactness traps do not enter these statements; the only compactness
used in the endpoint sketch above is equi-Lipschitz local uniform
compactness on finite-dimensional compact balls.

The hypotheses translate directly into ordinary Euclidean PDE language.
The targets contain the asserted equality, extension across the vertex,
pointwise upper bound, and global subsolution property. They are not
auxiliary lemmas substituted for Corollary 2.41. They do not prove the
separate supersolution part of Theorem 2.45(i).

## Mechanical checks

The existing export was current before the read-only `mfg.py coherence`
run. It reported 1129 notes and zero problems, with no warning for these
declarations and no argument-free Prop warning. Its general information
line concerned 436 upstream declarations without notes, not a hidden
hypothesis in these statements. The exported local closures of all four
targets were also inspected: every included non-theorem predicate is
parameterized; no fixed unproved proposition is assumed.

The challenge signatures were compared with the production signatures
and agree. No new Lean build or kernel replay was run for this audit.
The final report was checked with `mfg.py audit-form`.
