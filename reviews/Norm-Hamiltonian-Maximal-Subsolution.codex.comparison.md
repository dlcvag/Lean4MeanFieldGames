# Fidelity comparison: Norm Hamiltonian maximal subsolution

Auditor: codex. Source premises recorded before opening the note, production Lean, or challenge.

## Source premises and quantifiers

The checked source is Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`literature/books/Tran2021/chapter2-HJ.tex:1461`, especially Example 2.42
at lines 1548–1569, with the definitions at lines 1485–1496 and 1621–1628.
The bibliography key is `tranHamiltonJacobiEquationsTheory2021`; the registry identifies
this as the author's supplied source, so source line references take precedence over
publisher pagination. The notation appendix uses real Euclidean space and its Euclidean norm.

Before specialization, Section 2.7 assumes H is bounded and uniformly continuous on
R^n times each momentum ball, convex in momentum at every spatial point, and coercive
in momentum uniformly in position. The level mu is real. The critical value mu_* is
the infimum of levels admitting a globally Lipschitz viscosity subsolution of
H(x,Du)=mu off the origin, normalized to u(0)=0. For every mu >= mu_*, the maximal
subsolution is the pointwise supremum of all such subsolutions. The subsequent remark
identifies these with global subsolutions after subtracting their value at the origin.
The metric variant takes sup_v(v(x)-v(y)) over global Lipschitz subsolutions, for every
ordered pair x,y, with the second argument the vertex.

In Example 2.42 the Hamiltonian is fixed to H(x,p)=|p| for all x,p in R^n.
It satisfies the standing assumptions. Nonnegativity implies mu_* >= 0, and the
constant zero subsolution at level zero gives mu_*=0. For every real mu >= 0 and
every x, m_mu(x)=mu|x|. Thus m_1(x)=|x| solves |Du|=1 on R^n minus the origin,
with value zero at the vertex, but fails the global viscosity supersolution test at
zero. Translation invariance yields m_mu(x,y)=mu|x-y| for every x,y; this is a
consequence of the printed example and metric definition, rather than a separately
printed formula. There is no unspecified constant or selected witness in these
conclusions. The endpoint mu=0 is included; negative levels do not admit global
Lipschitz subsolutions.

The viscosity convention is continuous real-valued functions and tests of the test
function's gradient, with upper contacts for subsolutions and lower contacts for
supersolutions. Chapter 1, lines 389–486 gives the equivalent generalized-differential
form for the static equation; lines 378–387 allow local rather than strict extrema.
The printed Du in the evolution definition is the recorded test-gradient misprint,
not a license to differentiate a nonsmooth solution.

## Binder and hypothesis table

Write E = EuclideanSpace R (Fin n). Rows naming the five targets use their short
names. Repeated binders of the shared definitions are itemized once, with their
occurrences stated. There are no project-defined structures or bundles in any of
these five statement closures. In particular, `IsCoerciveStaticHamiltonian` is proved
for the norm Hamiltonian and used inside proofs; it is not an assumed bundle here.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` in `norm_mem_admissibleSubsolutionLevels_iff` | ruled (plan.md section 14, explicit Euclidean setting; zero-dimensional extension checked below) |
| `μ : ℝ` in `norm_mem_admissibleSubsolutionLevels_iff` | source |
| `n : ℕ` in `metricSubsolution_norm` | ruled (plan.md section 14, explicit Euclidean setting; zero-dimensional extension checked below) |
| `μ : ℝ` in `metricSubsolution_norm` | source |
| `hμ : 0 ≤ μ` in `metricSubsolution_norm` | source |
| `x : E` in `metricSubsolution_norm` | source |
| `y : E` in `metricSubsolution_norm`, arbitrary vertex | source |
| `n : ℕ` in `maximalSubsolution_norm` | ruled (plan.md section 14, explicit Euclidean setting; zero-dimensional extension checked below) |
| `μ : ℝ` in `maximalSubsolution_norm` | source |
| `hμ : 0 ≤ μ` in `maximalSubsolution_norm` | source |
| `x : E` in `maximalSubsolution_norm` | source |
| `n : ℕ` in `norm_isStaticViscositySolution_eikonal_punctured` | ruled (plan.md section 14, explicit Euclidean setting; zero-dimensional extension checked below) |
| `n : ℕ` in `norm_not_isStaticViscositySupersolution_eikonal_univ` | ruled (plan.md section 14, explicit Euclidean setting; zero-dimensional extension checked below) |
| Spatial argument in each fixed Hamiltonian lambda | source |
| Momentum argument `p : E` in each fixed Hamiltonian lambda | source |
| Unused scalar argument of `F(x,r,p) = ‖p‖ - 1` in the last two targets | typing |
| Argument `x : E` of the norm-function lambdas in the last two targets | source |
| `n` in `admissibleSubsolutionLevels`, `globalLipschitzSubsolutions`, `metricSubsolution`, `maximalSubsolution` and the static predicates, inherited from the targets | typing |
| `H : E → E → ℝ` in the first four shared definitions, fixed here to the norm Hamiltonian | source |
| `μ : ℝ` inside the admissible-level set, and as parameter of the subsolution and supremum definitions | source |
| Existential `v : E → ℝ` in nonemptiness of `globalLipschitzSubsolutions` | source |
| Candidate `v : E → ℝ` in `globalLipschitzSubsolutions` and in the supremum image | source |
| Existential Lipschitz bound `K : NNReal` in the candidate condition | standing |
| `LipschitzWith K v` in the candidate condition | source |
| Static global subsolution condition on each candidate `v` | source |
| `x : E` in the metric and maximal definitions | source |
| `y : E` in the metric definition; fixed to zero in the maximal definition | source |
| Spatial argument of `fun x _ p => H x p - μ` | source |
| Unused scalar argument of `fun x _ p => H x p - μ` | typing |
| Momentum argument of `fun x _ p => H x p - μ` | source |
| `Ω : Set E` in static predicates, fixed here to the whole or punctured space | source |
| `F : E → ℝ → E → ℝ` in static predicates, fixed here to the indicated residual | source |
| `u : E → ℝ` in static predicates, a candidate or the explicit norm | source |
| Every test point `x : E` in subsolution and supersolution conditions | standing |
| Membership `x ∈ Ω` in those conditions | standing |
| Every tested momentum `p : E` in those conditions | standing |
| Membership in the relative Fréchet superdifferential for the upper test | ruled (docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry, R13) |
| Membership in the relative Fréchet subdifferential for the lower test | ruled (docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry, R13) |
| `E : Type*` in the relative differential definitions, instantiated here to the concrete Euclidean space | typing |
| `[NormedAddCommGroup E]` in those definitions | typing |
| `[InnerProductSpace ℝ E]` in those definitions | typing |
| `Ω : Set E` in each relative differential, inherited from the static predicate | ruled (docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry, R13) |
| `u : E → ℝ` in each relative differential | source |
| Base point `x : E` in each relative differential | source |
| Candidate differential `p : E` in each set comprehension | source |
| Every `ε : ℝ` in the differential error estimate | standing |
| `0 < ε` in that estimate | standing |
| Nearby point `y` under `∀ᶠ y in 𝓝[Ω] x` | ruled (docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry, R13) |

The conjunction defining a solution requires both tests; it hides neither a regularity
hypothesis nor a conclusion used as a hypothesis. `LipschitzWith` and `NNReal` are
upstream types, not project bundles.

## Source against note, and note against Lean

The source files checked above match the SHA-256 values in
`paper_registry/inventory/Tran2021-sources.sha256`. The canonical bibliography entry
at `bibliography/mfgv10_nn.bib:16356` matches the cited author and title. The cited
Example 2.42 and source lines do contain the claimed norm example. The note's
reference to “Section 2.6” is a minor numbering discrepancy with the seventh section
in the supplied chapter source; the exact example label and line citation remove
ambiguity. No misprint listed for this example changes its mathematical content.

The note explicitly identifies its additions: exact characterization of all admissible
levels, the two-point version, the punctured PDE property coming from Theorem 2.39,
and the dimension-zero instance. These are justified consequences of the printed
material, not replacement targets that assume the desired answer. The entire norm
example is covered, including the supersolution obstruction and level zero.

The five targets occur at `lean/PDEBase/HamiltonJacobi/MaximalSubsolutionExamples.lean:122`,
`:152`, `:196`, `:206`, and `:223`. Their exported signatures are identical to those
in `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionExamples.lean:30`, `:38`,
`:45`, `:55`, and `:63`, respectively. The challenge imports the specification,
not its solution. The note's four numbered items express exactly these five
statements. The last target negates the full supersolution predicate, not just an
unrelated auxiliary property. No bound on x or restriction to a special vertex is
hidden in the two-point formula.

## Definition component verdicts

**Body: PASS.** `admissibleSubsolutionLevels` is nonemptiness of precisely the global
Lipschitz viscosity-subsolution class. The class is an existential finite Lipschitz
constant conjoined with the inequality H(x,p)-μ ≤ 0 for every supergradient.
`metricSubsolution` takes the supremum of v(x)-v(y); `maximalSubsolution` fixes y=0.
The static solution is the conjunction of the upper and lower tests with their
correct signs. These bodies are at
`lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:38` and
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49`.

**Carrier/type: PASS.** These are actual real-valued functions on finite-dimensional
real Euclidean space, a set of real levels, and real pointwise suprema. The norm is
the Euclidean norm, not the coordinate supremum norm. There is no quotient or
almost-everywhere carrier where point evaluation would be invalid. The relative
differentials return sets of Euclidean vectors representing covectors through the
inner product. Continuity is external to the static predicates under R13, but every
function tested in these targets is Lipschitz or the explicit continuous norm.

**Independence of representatives: PASS.** There are no representatives to choose.
The relative differential tests depend only on values in Ω. Both domains occurring
here are open; hence a neighbourhood of each test point lies in Ω and the relative
and ambient definitions coincide. The epsilon definition is the usual first-order
little-o inequality, including the harmless equality at y=x.

**Characterization: PASS on the stated scope.** In positive dimension the source's
punctured normalized class and the global difference class agree by Remark 2.40
and subtracting v(0). For this Hamiltonian and μ≥0 their common supremum is finite
and attained pointwise by the cone. Static predicates characterize the source's
viscosity notions here because the functions are continuous and the domains open.
The disclosed n=0 extension uses the global subsolution definition; it must not be
read as an assertion that the source's punctured admissible-level definition also
has the same levels in dimension zero. A punctured singleton is empty, so that
alternative would admit every real level. The note correctly defines item 1 using
the global class and explicitly marks the empty-domain meaning of item 3.

**Arbitrary choice and totalization: PASS on the stated scope.** The formulas contain
no explicit `Classical.choose`. The underlying real `sSup` uses classical choice
of a least upper bound; uniqueness makes that value independent of the choice. For μ≥0 the zero function is a candidate, and every candidate
increment is bounded above by μ‖x-y‖. Thus `sSup` is the genuine finite supremum.
For μ<0 the global candidate class is empty; the first target says so, while the
supremum identities deliberately require μ≥0. No claim about a maximal PDE solution
is obtained from the empty-set default. The related `criticalSubsolutionLevel`
definition is not in any of the five statement closures.

## Independent mathematical checks and dependence

For any global Lipschitz subsolution v, Rademacher gives a differentiability point
in positive dimension; the viscosity inequality there implies
0 ≤ ‖Dv‖ ≤ μ. Conversely, v=0 is a global subsolution for every μ≥0. This proves
the admissible-level characterization, including the endpoint, without assuming
existence as a premise. In dimension zero there is one point and only the zero
momentum: the same test reads 0≤μ directly.

Every such v at level μ≥0 is μ-Lipschitz. One way to see the sharp constant is that
all viscosity supergradients have norm at most μ; comparison with cones on balls
then bounds increments by μ times the distance. Equivalently, use the a.e. gradient
bound, mollification on the whole Euclidean space, and passage to the uniform limit
on compact sets. This avoids the invalid claim that an a.e. gradient bound can be
integrated along an arbitrary fixed line without justification. The cone
w(z)=μ‖z-y‖ is μ-Lipschitz. At any upper contact, moving in the direction opposite
the supergradient and taking the directional limit gives ‖p‖≤μ; therefore w is a
global viscosity subsolution and realizes w(x)-w(y)=μ‖x-y‖. Upper and lower bounds
prove the metric identity. Setting y=0 proves the maximal identity.

Away from zero, the norm has derivative x/‖x‖, whose norm is one. At the origin the
constant zero test touches from below and has gradient zero, yielding the residual
−1, so the supersolution condition fails. The proof at
`lean/PDEBase/HamiltonJacobi/MaximalSubsolutionExamples.lean:206` uses the nonzero-point
hypothesis before inverting ‖x‖. For n=0 the punctured domain is empty (as the note
says), the metric increments and cone values are all zero, and the same lower test
still disproves the global supersolution condition. These direct arguments verify
the harmless explicit Euclidean extension under plan.md section 14; they do not
extend the source's punctured critical-level convention to zero dimensions.

There is no free constant or selected solution in any conclusion. An existential
candidate in admissibility may depend on μ and n; zero works uniformly for μ≥0.
Its Lipschitz constant may depend on the candidate, as in the source. The cone used
to attain a supremum depends on μ and the vertex y and works for every x at once.
The sharp bound is exactly μ; it is not allowed to depend on x, y, or the candidate.
The obstruction uses the fixed point zero and the fixed zero test. All these
dependences agree with the printed example and its explicit extension.

## Vacuity, known traps, and mechanical findings

The positive-dimensional instances are substantive. For n=1, μ=1, x=1 and y=0,
the supremum is 1 and the obstruction to a global solution occurs at the distinct
vertex zero. At μ=0 the zero candidate remains and all increments are zero.
The only empty-domain case is n=0 for the punctured-solution target, explicitly
acknowledged in both note and Lean docstring; it is not the basis of the theorem
for positive dimensions. The negative target has an actual violating test in every
dimension.

There is no integral, scalar duality, weak L1 compactness, support convention, or
vector-valued target issue here. The derivative used in the level-exclusion proof
is at an explicitly established differentiability point; no zero-valued fallback
of `fderiv` supports the conclusion. The reciprocal in the punctured norm calculation
has a strictly positive denominator. All hypotheses have ordinary PDE meanings.

The current export was checked before running `mfg.py coherence`. That command
printed no fixed-proposition warning for these targets and no problem naming this
note. Inspection of all five exported local closures likewise found no argument-free
Prop-valued definition. The command exited with three stale generated-book-fragment
errors (the front-propagation, maximal-with-vertex, and discounted-value notes), plus
a project-wide count of upstream declarations without notes. These do not add a
hypothesis or change any of the five audited signatures. They are not represented
here as a successful project coherence check. No build or audit record was changed.

Verdict: PASS

The source, note, and five challenge/production statements agree on the explicit
norm example and the disclosed Euclidean extensions. The suprema are nonempty and
bounded on the asserted range, and the global supersolution failure is witnessed
by an actual lower test at the origin. Validation: `mfg.py audit-form`.
