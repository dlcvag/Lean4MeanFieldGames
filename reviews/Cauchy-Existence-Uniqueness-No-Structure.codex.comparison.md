# Fidelity comparison: Cauchy existence and uniqueness without structure

Auditor: codex. Date: 10 December 2026.

## Source reconstruction (written before opening the note, Lean or challenge)

The source is Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.38 (1911–1919),
Remark 1.37 (1874–1909), and the assumptions recalled at 1788–1812.
The bibliography key is `tranHamiltonJacobiEquationsTheory2021`.
The worktree has no local literature folder; I read the project's shared copy
of these source files. No other auditor's comparison was consulted.

For each finite Euclidean dimension n and each time-independent real Hamiltonian
H(x,p) on R^n × R^n, assume:

1. For every R > 0, H is bounded and uniformly continuous on R^n × B(0,R).
2. H is uniformly coercive in momentum: for every real level A there is a
   radius R such that H(x,p) > A for every x and every |p| > R.
3. Initial data u₀ are C¹ with finite global C¹ norm, hence bounded with bounded
   gradient (1690–1698). The sentence following Theorem 1.38 explicitly permits
   instead bounded, uniformly continuous, globally Lipschitz initial data.

There exists a viscosity solution of u_t + H(x,Du) = 0 for all x and t > 0,
with u(x,0) = u₀(x). It is globally Lipschitz in both space and nonnegative
time, with some C > 0 bounding |u_t| + |Du| almost everywhere. The constants
may depend on H, u₀ and dimension, but not on x, t or a finite horizon.
Uniqueness is asserted in Theorem 1.38; Remark 1.37 explicitly establishes
uniqueness among Lipschitz viscosity solutions by modifying H outside the
bounded set of tested momenta. Remark 1.21 (998–1018) additionally explains
comparison with a BUC solution when one solution is Lipschitz. Thus a claim
only about Lipschitz competitors must make that scope explicit.

The source convention is BUC on each finite time strip (Definition 1.5,
316–331), not boundedness over all nonnegative time. Subsolution and
supersolution inequalities use C¹ touching tests at interior space-time
points, with initial order at time zero. For comparison the two initial data
are ordered; uniqueness specializes to equal initial data. The comparison
argument on a fixed T > 0 should include both endpoints by continuity.
No global Lipschitz structure bound on H is assumed here. The coercivity and
BUC assumptions are actual assumptions, not presumed consequences of continuity.

The source's test-gradient typo is recorded in
`paper_registry/misprints/Tran2021.md`, row 1: the gradient is that of the
touching test, not the potentially nondifferentiable solution. Row 26 records
the incorrect upper-barrier sign in the proof of Theorem 1.36. The upper
barrier is u₀ + C₀t, as the preceding Perron construction confirms.

## Verdict and scope

Verdict: PASS

The three statements correctly express the note's comparison, Lipschitz-class
uniqueness, and existence with uniqueness in that class. The existence result
really supplies a solution; neither its existence nor comparison is assumed.
This is a pass for the explicitly restricted result, under `plan.md`, section 7,
“Restricted statements and project lemmas”, not a certification of unrestricted
BUC uniqueness or of the nonsmooth-data extension following Theorem 1.38.
The Statement and Fidelity sections disclose both restrictions. No excess
hypothesis or false mathematical assertion in the three targets was found.

Inspected declarations:

- `lean/PDEBase/HamiltonJacobi/CauchyExistenceNoStructure.lean:254`, comparison;
- `lean/PDEBase/HamiltonJacobi/CauchyExistenceNoStructure.lean:427`, uniqueness;
- `lean/PDEBase/HamiltonJacobi/CauchyExistenceNoStructure.lean:492`, existence and uniqueness;
- `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:60`, `:82`, `:103`,
  the three predicates in their statement closure;
- `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceNoStructure.lean`.

Whitespace-normalized source-text comparisons of each complete theorem signature
against its challenge returned MATCH for all three. This was a text check,
not a new compilation or kernel replay. No other comparison was read.

## Source against note

The source's uniform coercivity, boundedness and uniform continuity on momentum
slabs, autonomous equation, initial trace, and global-in-time Lipschitz estimate
are all retained in item (3). The explicit Lipschitz uniqueness class agrees
with Remark 1.37 and is narrower than the usual reading of Theorem 1.38 together
with Definition 1.5. The note expressly says that unrestricted BUC uniqueness
has not been proved. That meets the restricted-result ruling: the Statement
names the class and the Fidelity section identifies what is missing. The C¹
data are exactly the printed theorem's hypotheses; the note also discloses that
it does not formalize the ensuing BUC-and-Lipschitz-data extension. This is not
an omitted exponent endpoint.

Items (1) and (2) spell out the comparison mechanism invoked in Remark 1.37
via Remark 1.21. They do not pretend that their precise finite-horizon formula
is printed verbatim. Coercivity is unnecessary for comparison once test
gradients are bounded; it is needed for existence and its spatial bound.
The single closed momentum ball in (1) is sufficient, including its boundary.
The note explains this localization and supplies a proof idea. My independent
justification is given below.

One explanatory caveat: the note's assertion that unrestricted uniqueness
“would need every such solution to be Lipschitz” is stronger than necessary
as a claim about possible proof methods. A comparison argument using one
known Lipschitz solution can establish unrestricted uniqueness without first
proving a separate regularity theorem for every competitor; Remark 1.21,
third item, describes that strategy in the static setting. This does not
invalidate the narrower theorem actually stated and proved here. Likewise,
the remarks about circularity describe the printed proof's presentation,
not an additional hypothesis in Lean.

## Binder and hypothesis tables

Write E = EuclideanSpace ℝ (Fin d) and E* = E →L[ℝ] ℝ. The finite-dimensional
real dual is isometrically identified with the source's momentum R^d. Points
are stored as (t,x) instead of (x,t). These are representations, not changes
of PDE. Each table distinguishes separate top-level hypotheses. The subsequent
expansion tables cover internal quantifiers and every component of the project
predicates; identical schemas repeated in several targets have the same rows
and classification at every occurrence. There are no project-defined structure
bundles with additional fields in these signatures.

### Comparison

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Finite Euclidean spatial dimension; zero dimension checked below. |
| `T : ℝ` | source | Arbitrary finite horizon of Cauchy comparison. |
| `Λ : ℝ` | source | A common spatial Lipschitz bound, as in bounded-gradient comparison. |
| `M : ℝ` | source | Uniform bound for H on the momenta being tested. |
| `hT : 0 < T` | source | Nonempty positive time interval. |
| `hΛ : 0 ≤ Λ` | standing | Nonnegative Lipschitz constant, including zero. |
| `H : E → E* → ℝ` | source | Time-independent Hamiltonian. |
| `hH_bdd` | source | Boundedness on the relevant momentum slab. |
| `hH_uc` | source | Uniform continuity on that slab; localization justified below. |
| `u : ℝ × E → ℝ` | source | Candidate subsolution, with a harmless total extension. |
| `v : ℝ × E → ℝ` | source | Candidate supersolution, with a harmless total extension. |
| `hu_bdd` | standing | Source BUC convention for u on the finite closed strip. |
| `hu_uc` | standing | Uniform continuity part of the same convention. |
| `hv_bdd` | standing | Source BUC convention for v. |
| `hv_uc` | standing | Uniform continuity part for v. |
| `hu_lip` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicit restriction to spatially Lipschitz u at every nonnegative time. |
| `hv_lip` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Same explicit restriction for v; both-Lipschitz comparison is stated openly. |
| `hu_sub` | source | Interior viscosity subsolution inequality. |
| `hv_sup` | source | Interior viscosity supersolution inequality. |
| `hinit` | source | Ordered initial traces, implicit in the source's Cauchy sub/supersolutions. |
| Conclusion `p : ℝ × E` | source | Arbitrary point at which order is claimed. |
| Conclusion `p ∈ Icc 0 T ×ˢ univ` | source | Order on the whole closed strip, including both time endpoints. |

The hypothesis at every t ≥ 0 is stronger than needed outside [0,T], but the
Statement explicitly says this and it is covered by the restriction ruling.
It imposes no restriction on possible data on [0,T]: extend constantly in time
beyond T to preserve the same spatial bound. The note's M ≥ 0 is implicit in
Lean: evaluate `hH_bdd` at x = 0, p = 0 using `hΛ` to obtain M ≥ 0.

### Uniqueness

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Same finite Euclidean convention. |
| `H : E → E* → ℝ` | source | Autonomous Hamiltonian. |
| `hH_bdd` | source | Bounded on every bounded-momentum slab. |
| `hH_buc` | source | Uniformly continuous on every positive-radius open momentum slab. |
| `g : E → ℝ` | source | Common initial datum. |
| `hg` | standing | Bounded initial datum in the source's BUC setting. |
| `u : ℝ × E → ℝ` | source | First solution. |
| `v : ℝ × E → ℝ` | source | Second solution. |
| `hu_lip` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicit uniqueness class, as in Remark 1.37. |
| `hv_lip` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Same restriction on the second solution. |
| `hu_sol` | source | u solves the PDE on every positive finite open strip. |
| `hv_sol` | source | v solves the same PDE. |
| `hu_init` | source | u has initial trace g. |
| `hv_init` | source | v has initial trace g. |
| Conclusion `t : ℝ` | source | Arbitrary time. |
| Conclusion `0 ≤ t` | source | Uniqueness on the physical time domain. |
| Conclusion `x : E` | source | Every spatial point. |

There is no coercivity assumption in this target, consistently with the
bounded-gradient comparison argument. There is no missing regularity assumption
on g: its Lipschitz regularity follows from `hu_lip` at t = s = 0 and `hu_init`.

### Existence and uniqueness

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Same finite Euclidean convention. |
| `H : E → E* → ℝ` | source | Autonomous Hamiltonian. |
| `hH_bdd` | source | Bounded on each bounded-momentum slab. |
| `hH_buc` | source | Uniform continuity on each positive-radius slab. |
| `hcoer` | source | Uniform coercivity, with the radius chosen before x and p. |
| `u₀ : E → ℝ` | source | Initial datum. |
| `hu₀ : ContDiff ℝ 1 u₀` | source | C¹ hypothesis of the printed theorem. |
| `hu₀_bdd` | source | Bounded value component of the finite C¹ norm. |
| `hDu₀` | source | Bounded derivative component of the finite C¹ norm. |
| Existential `U : ℝ × E → ℝ` | source | An actual solution on all nonnegative times. |
| Initial-trace conclusion `∀ x, U (0,x) = u₀ x` | source | Exact initial condition. |
| Boundedness conclusion on each `[0,T]` | standing | Finite-strip BUC convention, not uniform boundedness for all t. |
| Uniform-continuity conclusion on each `[0,T]` | standing | Finite-strip BUC convention. |
| Viscosity-solution conclusion on every `(0,T)` | source | PDE at every positive time. |
| Joint Lipschitz conclusion for U | source | Global-in-space-and-time estimate of Theorem 1.38. |
| Competitor `V : ℝ × E → ℝ` | source | Universally quantified competitor, after U has been chosen. |
| Competitor's joint Lipschitz hypothesis | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicitly disclosed restricted uniqueness class. |
| Competitor's viscosity-solution hypothesis | source | V solves the same PDE on every positive finite horizon. |
| Competitor's initial-trace hypothesis | source | V has datum u₀. |
| Final equality's `t : ℝ` | source | Arbitrary comparison time. |
| Final equality's `0 ≤ t` | source | Physical time domain, including zero. |
| Final equality's `x : E` | source | Arbitrary spatial point. |

### Quantifiers within the preceding assumptions and conclusions

The rows below apply to each occurrence of the indicated schema, including
both u and v and both U and V where appropriate. Bounds are existentially
quantified before the points on which they are uniform.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Every-slab `hH_bdd`: `R : ℝ` | source | Arbitrary radius; nonpositive radii add no condition beyond positive radii. |
| Every-slab `hH_bdd`: `∃ M : ℝ` | source | Bound may depend on R and H. |
| Every `hH_bdd`: `x : E` | source | Uniform over all spatial points. |
| Every `hH_bdd`: `p : E*` | source | Arbitrary momentum in the slab. |
| Every `hH_bdd`: `‖p‖ ≤ R` or `‖p‖ ≤ Λ` | source | Membership in the bounded momentum set. |
| Every `hH_buc`: `R : ℝ` | source | Arbitrary momentum radius. |
| Every `hH_buc`: `0 < R` | source | Source uses positive open-ball radii. |
| `hcoer`: `M : ℝ` | source | Arbitrary coercivity level. |
| `hcoer`: `∃ R : ℝ` | source | Radius depends on M and H, not on x or p. |
| `hcoer`: `x : E` | source | Uniform coercivity over space. |
| `hcoer`: `p : E*` | source | All sufficiently large momenta. |
| `hcoer`: `R ≤ ‖p‖` | source | Outside the chosen ball. |
| `hg` and `hu₀_bdd`: `∃ M : ℝ` | source | A global bound for the chosen initial datum. |
| `hg` and `hu₀_bdd`: `x : E` | source | Bound at every point. |
| `hDu₀`: `∃ L₀ : ℝ` | source | Global derivative bound. |
| `hDu₀`: `x : E` | source | Uniform over space. |
| Comparison `hu_lip` and `hv_lip`: `t : ℝ` | source | Spatial bound on each time slice. |
| Comparison `hu_lip` and `hv_lip`: `0 ≤ t` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicit nonnegative-time extension of the finite-strip hypothesis. |
| Comparison `hu_lip` and `hv_lip`: `x : E` | source | First spatial point. |
| Comparison `hu_lip` and `hv_lip`: `y : E` | source | Second spatial point. |
| Every joint Lipschitz schema: `∃ L : ℝ` | source | Spatial constant for that particular function. |
| Every joint Lipschitz schema: `∃ K : ℝ` | source | Temporal constant for that particular function. |
| Every joint Lipschitz schema: `0 ≤ L` | standing | Nonnegative Lipschitz constant. |
| Every joint Lipschitz schema: `0 ≤ K` | standing | Nonnegative Lipschitz constant. |
| Every joint Lipschitz schema: `t : ℝ` | source | First time. |
| Every joint Lipschitz schema: `0 ≤ t` | source | First time is physical. |
| Every joint Lipschitz schema: `s : ℝ` | source | Second time. |
| Every joint Lipschitz schema: `0 ≤ s` | source | Second time is physical. |
| Every joint Lipschitz schema: `x : E` | source | First spatial point. |
| Every joint Lipschitz schema: `y : E` | source | Second spatial point. |
| Each finite-strip boundedness, uniform-continuity or PDE clause: `T : ℝ` | source | Every finite horizon, with one fixed function. |
| Each such clause: `0 < T` | source | Positive finite horizon. |
| Every initial-trace/order clause: `x : E` | source | Initial condition everywhere, not almost everywhere. |

### Expanded project definitions

These rows apply separately to every occurrence of the corresponding predicate,
including the two conjuncts of `IsViscositySolution`. Mathlib's continuous
linear maps are genuine linear continuous functionals, not a project bundle
containing additional PDE premises.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Each predicate's implicit `d : ℕ` | typing | Carries the spatial type already selected by the theorem. |
| Each predicate's `I : Set ℝ` | typing | Instantiated here as the open interval `(0,T)`. |
| Each predicate's time-dependent `H` parameter | typing | Instantiated as `fun _ x p => H x p`; time dependence is discarded. |
| Each predicate's `u` parameter | typing | The candidate function already quantified by the theorem. |
| Subsolution test `φ : ℝ × E → ℝ` | source | Every touching test function. |
| Subsolution `ContDiff ℝ 1 φ` | source | C¹ test; global extension does not limit the local test class. |
| Subsolution `t₀ : ℝ` | source | Every tested time. |
| Subsolution `t₀ ∈ I` | source | Interior time. |
| Subsolution `x₀ : E` | source | Every spatial point. |
| Subsolution `IsLocalMaxOn (u - φ) (I ×ˢ univ) (t₀,x₀)` | source | Touching from above, with normalization and strictness unnecessary. |
| Supersolution test `φ : ℝ × E → ℝ` | source | Every touching test function. |
| Supersolution `ContDiff ℝ 1 φ` | source | C¹ test. |
| Supersolution `t₀ : ℝ` | source | Every tested time. |
| Supersolution `t₀ ∈ I` | source | Interior time. |
| Supersolution `x₀ : E` | source | Every spatial point. |
| Supersolution `IsLocalMinOn (u - φ) (I ×ˢ univ) (t₀,x₀)` | source | Touching from below. |
| Solution component `IsViscositySubsolution I H u` | source | Subsolution half of the PDE. |
| Solution component `IsViscositySupersolution I H u` | source | Supersolution half of the PDE. |

## Definitions: separate checks

**Body: PASS.** The subsolution tests
Dφ(t₀,x₀)(1,0) + H(x₀,Dφ(t₀,x₀) composed with inr) ≤ 0; the
supersolution reverses the inequality. These are precisely the time derivative
and spatial differential with the correct sign. The solution predicate is their
conjunction. Initial traces and BUC regularity are intentionally separate.

**Carrier/type: PASS.** Functions are real-valued on explicit finite Euclidean
space-time. Momentum covectors have the correct norm under the Riesz
identification. Product max distance instead of a Euclidean space-time norm
does not change uniform continuity or existence of Lipschitz constants.

**Representatives and extension independence: PASS.** There are no quotient or
almost-everywhere representatives. Local extrema are relative to the time
domain; the domain here is open. Thus changing u outside `(0,T) × E` cannot
change the PDE tests. Initial values and endpoint order are specified
separately. The predicates' relative-extremum change is documented in
`docs/SPEC_CHANGES.md` under the viscosity-definition entry ending at line 486;
on these open intervals it has exactly the source meaning.

**Characterization: PASS in these statements.** Given a local C¹ touching test,
multiply its local expression by a smooth cutoff equal to one near contact
and extend it to obtain an admissible global C¹ test with the same first jet.
Conversely a global test is a local one. Adding a constant normalizes its value;
adding or subtracting a small positive squared distance makes a non-strict
contact strict without changing the first derivative. Thus global C¹ tests,
non-strict extrema, and absence of a test-value equality do not weaken the
viscosity condition. The source's finite-strip BUC requirement is supplied
explicitly in comparison and follows for uniqueness competitors from bounded
initial data and their joint Lipschitz bounds. No discontinuous candidate is
smuggled into the asserted uniqueness class.

**Arbitrary choice/junk dependence: PASS.** These predicates use no
`Classical.choose`, conditional fallback, integral, supremum or quotient
representative. `fderiv` is evaluated only on a globally C¹ test, or on u₀
with the separate `ContDiff` hypothesis. It therefore cannot be the zero value
assigned at nondifferentiability. The existential U is a mathematical witness;
uniqueness is asserted on nonnegative times only, not for its arbitrary
negative-time extension.

## Independent mathematical check and witness dependencies

For comparison, a test touching a Λ-spatially-Lipschitz function has spatial
differential of operator norm at most Λ: restrict to directions at fixed time,
take one-sided difference quotients of the touching inequality, then use both
directions. Consequently only H on the closed momentum ball is consulted.
Uniformly approximate its bounded uniformly continuous restriction from below
by the infimum of H(y,q) + k(‖x-y‖ + ‖p-q‖) over ‖q‖ ≤ Λ.
The set is nonempty (q = 0 is allowed) and the expressions are bounded below
by −M. For each δ > 0 choose a uniform-continuity radius r > 0 and
k ≥ max(2M/r,0). Near pairs have oscillation below δ; far pairs incur a
penalty at least 2M. Thus H − δ ≤ H_k ≤ H on the slab and H_k is globally
Lipschitz in each variable. Apply standard Cauchy comparison to u and
v + δt for H_k, then let δ decrease to zero. This proves the localized
comparison claim without coercivity or a structural condition on H, including
Λ = 0. Continuity gives order at t = T; `hinit` gives it at t = 0.

For uniqueness, choose Λ = max(L_u,L_v). The common bounded datum and
time-Lipschitz bounds give boundedness on every finite strip; joint
Lipschitz bounds give uniform continuity. Apply comparison in both directions
on [0,t+1]. No common bound on the competitors' individual Lipschitz constants
is assumed. Coercivity plays no role in this step.

For existence, the source's Perron construction uses barriers u₀ ± Kt, with
K bounding H(x,Du₀(x)). Coercivity supplies a spatial gradient threshold L;
the time-translation argument supplies the global temporal bound. The imported
theorem `exists_bounded_uc_viscositySolution_cauchy` in
`lean/PDEBase/HamiltonJacobi/PerronCauchyExistence.lean:58` has exactly these
analytic hypotheses and supplies U, its trace, finite-strip BUC, the PDE,
and a global joint Lipschitz bound. The audited wrapper derives continuity of
H from uniform continuity on open slabs, invokes that theorem, and applies
the preceding uniqueness result. It introduces no assumed comparison theorem,
pre-existing solution, continuity of a Perron envelope, or opaque proposition
into its public premises.

The output U is selected after H, u₀ and d and before any competitor V, time
or point. Its constants L,K can depend on those fixed data and their bounds,
but not on T,t,s,x,y or V. Each competitor has its own existential L,K.
Finite-strip boundedness constants may depend on T; the global Lipschitz
constants may not. These dependencies match the source. The Lipschitz bound
implies the printed a.e. derivative bound by finite-dimensional Rademacher,
with C chosen larger than L+K. That corollary is not itself a formal target;
the note expressly says Rademacher has not been formalized here.

Closed/open balls do not add an assumption in the all-radius targets: to
bound a closed ball of radius R use the source's open ball of radius
max(R,0)+1. The reverse implication follows by restriction. Negative R gives
an empty closed ball, while R = 0 is controlled by any positive open ball.
Uniform coercivity using non-strict inequalities is equivalent to the source's
limit: increase the requested level and radius when strict inequalities are
needed. No infimum over x is evaluated in Lean.

## Vacuity, boundary cases, readability and known traps

The hypotheses have elementary simultaneous witnesses in every dimension:
H(x,p) = ‖p‖, u₀ = g = 0 and U = u = v = 0. The norm Hamiltonian is
uniformly continuous and bounded on bounded momentum slabs, and coercivity
holds with radius max(M,0). The constant solution passes both viscosity tests
because a differentiable function touching a constant at an interior extremum
has zero first derivative. For comparison take T = 1, Λ = 0 and M = 0.
These witnesses were checked mathematically, not added as Lean declarations.
For a nonstationary check, H(x,p) = ‖p‖ + 1 and U(t,x) = −t show why only
finite-strip boundedness is asserted. No all-time boundedness is hidden.

In dimension zero E has one point and only the zero covector. The equation
reduces to U'(t) + H(0,0) = 0, with solution u₀(0) − t H(0,0), so allowing
d = 0 is sound. Coercivity can then be satisfied by a radius excluding that
single momentum; this is harmless because the remaining scalar equation is
still genuinely imposed. T = 0 is excluded only in finite-strip hypotheses;
the conclusions still include initial time, and equality for every t ≥ 0 is
obtained from a positive horizon. Λ = 0 and zero Lipschitz constants are allowed.

The proof-internal infimum used for approximation is not a junk infimum:
its index type is inhabited and its values are bounded below, explicitly
checked at `CauchyExistenceNoStructure.lean:164` and following lines. The
division in choosing k has positive denominator r; δ uses T+1 > 0.
Neither construction is part of a public hypothesis. No integral or division
occurs in the target statements. No L∞ duality identification, weak L¹
compactness, compact-support/density argument, or unsupported vector-valued
extension is used. The target is real-valued in finite dimension. All
hypotheses have the standard mathematical descriptions given in the tables.

The targets are substantial: comparison on a whole strip, equality of
independently supplied solutions, and an actual existential solution with
uniqueness. They are not merely consistency lemmas or implications assuming
their own conclusions. The disclosed restrictions mean this pass must not be
used to count the unrestricted source theorem as fully covered.

## Mechanical checks and limits

`mfg.py coherence` was run read-only. It reported no argument-free `Prop`
warning for these statements (indeed none was printed). Direct inspection of
the statement closure agrees: the only project predicates are the parameterized
viscosity definitions expanded above. There is no unproved fixed proposition
hidden as a bundle field.

The command exited with two generated-content problems:

- `book/PDEBase/HamiltonJacobi/Cauchy-Existence-Uniqueness-No-Structure.tex`
  does not match its note;
- `docs/ledger.csv` is out of date.

It also printed the aggregate informational notice that 426 upstream
declarations have no note yet. These are synchronization/documentation findings,
not counterexamples to the audited statements. I did not regenerate the book
or ledger, because the authorized change is this comparison only. The present
audit compares the current note and Lean directly, not the stale generated
book fragment. No build, audit recording, approval, review command or git write
was run.

Validation: `mfg.py audit-form` reported “the form is right (PASS)”.
