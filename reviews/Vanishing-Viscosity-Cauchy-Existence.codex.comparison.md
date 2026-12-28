# Fidelity comparison: Vanishing-Viscosity-Cauchy-Existence

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter1-HJ.tex`, lines 229–271,
309–330, 655–675, and 1268–1310; bibliography key
`tranHamiltonJacobiEquationsTheory2021` identifies Tran's 2021 AMS book.
The source is available in the main checkout's literature directory.

The spatial domain is Euclidean R^n. The autonomous equation has a given
Hamiltonian H(p) and initial datum u0 in BUC intersect Lip. For every positive
viscosity epsilon the source assumes a unique smooth solution on nonnegative
time, with initial trace u0 and PDE ut + H(Du) = epsilon Delta u for t > 0.
There exists C > 0, independent of epsilon in (0,1), bounding |ut| + |Du|
at every spatial point and nonnegative time. The conclusion is existence of
a decreasing positive sequence tending to zero and a continuous locally uniform
limit which solves the first-order Cauchy problem in the viscosity sense.
The sequence and limit may depend on H, u0 and the approximating family.
Viscosity tests occur at interior times; the initial value is a separate condition.
BUC is explicitly bounded uniform continuity, and Lip means global Lipschitz.

The later Bernstein section permits H(x,p), assumes u0 is C^2 with finite C^2
norm, H is C^2, H and DpH are BUC on each momentum ball uniformly in x,
and a coercivity limit involving H^2/2 + DxH dot p. These assumptions imply
existence of sufficiently smooth viscous solutions with bounded gradient,
and the theorem gives a derivative bound independent of epsilon in (0,1).
Neither passage defines a globally bounded Hamiltonian bundle, an ambient
negative-time extension, or a named closed-strip solution bundle. Those would
need to be identified as project definitions or explicit restrictions, not as
verbatim source definitions.

## Source against note, then note against Lean

The note is explicitly the data-only specialization combining Theorems 1.13 and
1.25. Its Statement names C³ Hs, absolute coercivity, C² bounded datum, n≥1 and
the small-viscosity range. Its Fidelity section explicitly excludes the continuous-H,
merely Lipschitz-data case. Sections 14 and 16 of `docs/TRAN2021_PLAN.md` record
this construction and the regularity/range decisions. Absolute coercivity, not
Hs tending to positive infinity, is correct: for H independent of x the Bernstein
quantity is Hs²/2. Negative coercive Hamiltonians are therefore not accidentally
excluded. The restriction is substantive, but it is not hidden or presented as
the conditional theorem for arbitrary data.

Both signatures in `lean/PDEBase/HamiltonJacobi/VanishingViscosityCauchy.lean:157`
and :238 match the note, and match the two challenge signatures in
`Challenges/PDEBase/HamiltonJacobi/VanishingViscosityCauchy.lean:43` and :69.
The challenge imports only Mathlib and the two Spec modules, not its solution.
The first conclusion is for arbitrary admissible E; the second existentially
chooses E. The proof actually uses 1/(n*(k+2)), with a strictly positive denominator.
The coordinate swap and inverse Riesz map have the correct orientations.

## Binder and field inventory

Constructor `.mk` arguments are exactly the parameters and individual fields listed below; there is no additional constructor premise. Quantifiers inside fields are included explicitly.

| Binder or hypothesis | Classification |
|---|---|
| n : natural number, implicit except in Eucl | standing |
| Hs : Eucl n → real | source |
| hn : 0<n | standing |
| hHs : ContDiff real 3 Hs | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| hcoer : absolute coercivity of Hs | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| N : real, universal in hcoer | source |
| R : real, existential after N in hcoer | source |
| p : Eucl n, universal in hcoer | source |
| R ≤ norm p in hcoer | source |
| u0 : Eucl n → real | source |
| A0 : real bound for u0 | typing |
| A1 : real bound for Du0 | typing |
| A2 : real bound for D²u0 | typing |
| InitialDatum.contDiff: C² u0 | source |
| InitialDatum.bound0: every y, norm u0 y ≤ A0 | source |
| InitialDatum.bound1: every y, norm fderiv u0 y ≤ A1 | source |
| InitialDatum.bound2: every y, norm fderiv (fderiv u0) y ≤ A2 | source |
| hu0 : InitialDatum u0 A0 A1 A2 (fields above) | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| E : natural → real; input in first form, existential in second | source |
| hE: every k, 0<E k | source |
| hE: every k, E k * n < 1 | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026) |
| hE0: Tendsto E atTop (nhds 0) | source |
| C : real, existential uniform derivative bound | source |
| U : natural → Eucl n × real → real, existential family | source |
| k : natural, universal family index | source |
| global solution conjunct at each k | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| T : real, universal strip endpoint | source |
| 0<T for bounded classical class and uniqueness | source |
| bounded classical solution conjunct at each k and T | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| v : Eucl n × real → real, universal uniqueness competitor | source |
| competitor satisfies bounded classical class for every positive T | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| competitor has v(x,0)=u0(x) for every x | source |
| x : Eucl n, universal in uniqueness, estimates and trace | source |
| t : real, universal in uniqueness and derivative estimate | source |
| 0≤t in uniqueness conclusion | source |
| 0<t in derivative estimate | typing |
| sigma : natural → natural, existential subsequence map | source |
| StrictMono sigma | source |
| u : real × Eucl n → real, existential limit | source |
| j : natural, subsequence convergence index | typing |
| z : real × Eucl n, coordinate swap in convergence | typing |
| Tendsto (E composed with sigma) atTop (nhds 0) | source |
| ContinuousOn u on nonnegative-time half-space | source |
| TendstoLocallyUniformlyOn on nonnegative-time half-space | source |
| initial trace u(0,x)=u0(x) | source |
| IsViscositySolution on positive-time half-space | source |
| Global.init: every x, U(k)(x,0)=u0(x) | source |
| Global.closed: every T>0, exists A0,A1,A2 and closed solution | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.T : real strip endpoint | typing |
| Closed.A0 : real value bound | typing |
| Closed.A1 : real first derivative bound | typing |
| Closed.A2 : real second derivative bound | typing |
| Closed.heat : IsHeatRegular T u (fields expanded below) | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.smooth: every t in [0,T], C² spatial slice | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.eq: every p=(x,t) in univ × (0,T), the classical PDE | source |
| Closed.dx1_cont: continuity of dx1 on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.dx2_cont: continuity of dx2 on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.bound0: every x and every t in [0,T], norm u ≤ A0 | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.bound1: every x and every t in [0,T], norm dx1 ≤ A1 | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.bound2: every x and every t in [0,T], norm dx2 ≤ A2 | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.heat.x_smooth: every t in (0,T], C² spatial slice | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.heat.t_smooth: every x, C¹ time slice within (0,T] | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.heat.dx_cont: every i : Fin n, joint continuity of first coordinate derivative | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.heat.dxx_cont: every i and j : Fin n, joint continuity of second coordinate derivative | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.heat.dt_cont: joint continuity of the within time derivative | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| Closed.heat.cont: continuity on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| BoundedClassical.x_smooth: every t in (0,T], C² spatial slice | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| BoundedClassical.t_smooth: every x, C¹ time slice within (0,T] | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| BoundedClassical.cont: continuity of u on the closed strip | source |
| BoundedClassical.bdd: exists C : real, every p in the closed strip has abs u p ≤ C | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| BoundedClassical.grad_bdd: exists G : real, every p in the positive-time strip has norm gradient ≤ G | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| BoundedClassical.eq: every p in univ × (0,T], PDE with derivWithin | source |
| Viscosity.I = Ioi 0 | source |
| Viscosity.H(t,x,p) = Hs(rieszSymm n p) | typing |
| Viscosity.u = the limit u | source |
| Viscosity.subsolution conjunct | source |
| Viscosity.supersolution conjunct | source |
| phi : global C¹ test function, universal in both conjuncts | source |
| ContDiff real 1 phi in both conjuncts | source |
| t0 : real in I, universal in both conjuncts | source |
| x0 : Eucl n, universal in both conjuncts | source |
| IsLocalMaxOn of u-phi at (t0,x0) for subsolution | source |
| IsLocalMinOn of u-phi at (t0,x0) for supersolution | source |
| time derivative plus H of spatial differential ≤0 / ≥0 | source |

## Dependencies, strength, and mathematical checks

For the first form, the quantified C may depend on Hs, u0, its bounds, n and the
whole input sequence E, but not on k, x or t. The proof is stronger: it takes C
from Theorem 1.25 before selecting the family, hence independent even of E.
U_k may depend on epsilon_k and the fixed data. Sigma and the limit may depend
on the family; no canonical limit is promised. The strip bounds inside each global
solution may depend on T and k. They do not replace the single uniform C.
The second form makes E existential after the data, exactly as the note states.

Proof sketch independently checking the composition: C³ of Hs gives bounds on
its derivatives on compact momentum balls; composing with projection gives the
uniform-in-position Hamiltonian bounds. Absolute coercivity implies divergence
of Hs²/2. The bounded C² datum and Bernstein construction give the global
classical family, uniqueness in the stated bounded-gradient class, and one
uniform derivative bound. The latter gives uniform space/time Lipschitz bounds
on the closed half-space by integrating along segments and taking limits to t=0.
The initial value bound gives local uniform value bounds. Diagonal Arzela–Ascoli
on compact exhaustions yields a subsequence converging locally uniformly.
At a smooth strict contact, nearby contacts for the approximants and the PDE
let epsilon times the test Laplacian tend to zero, producing the viscosity
inequalities. Initial equality passes through convergence at t=0. This is the
source argument with the assumed family supplied rather than assumed.

The source's decreasing viscosities can be recovered by thinning any positive
sequence tending to zero to a strictly decreasing subsequence, then thinning again
for convergence. StrictMono sigma alone does not state decreasing E(sigma j),
but this elementary refinement loses none of the existence conclusion. The
chosen E in the second proof is already strictly decreasing.

The written derivative estimate is for t>0, whereas the book writes t≥0.
There is a substantive representational reason: ambient negative-time values
are arbitrary, so an ambient derivative at zero is not the right endpoint notion.
No initial derivative control is mathematically lost here. On any closed strip,
D²U and DU extend continuously to zero and the PDE gives a continuous right
extension of Ut, namely epsilon*Delta u0 - Hs(Du0). The fundamental theorem
of calculus (or the one-variable mean value theorem followed by the limit at
zero) gives the genuine right derivative at zero with that value. Taking the
limit in the positive-time uniform bound gives the source's endpoint estimate.
This explanation makes the disclosed t>0 formulation equivalent to the natural
one-sided reading at zero, rather than a lost endpoint case.

IsViscositySolution itself only bundles the two test inequalities. Continuity and
initial data are separate conjuncts here; BUC on every finite strip follows from
the inherited uniform Lipschitz bound and bounded u0, so the source's solution
class is not lost. Global C¹ tests suffice: multiply a local test by a smooth
cutoff equal to one near the contact point. Strictness and equality at contact
can be obtained by shifting the test and adding/subtracting a small squared
distance without altering its differential at contact. Relative and ambient
local extrema agree on the open positive-time domain. The derivative is of the
test, not of the nonsmooth limit: this correctly reads the printed misprint in
Definition 1.5, already recorded as row 1 of `paper_registry/misprints/Tran2021.md`.
Row 29 records the small-viscosity restriction used here; it is a limitation of
the supplied Bernstein proof, not evidence that the wider theorem is false.

Every nested solution field is listed in the table. Eucl is finite-dimensional
Euclidean space; rieszSymm is the inverse inner-product duality, with no
representative ambiguity or arbitrary choice. The total spatial derivatives in
these bundles are protected by C²; positive-time ambient derivatives are
protected by the time regularity on a larger strip. The viscosity tests are C¹.
No zero fallback proves a PDE. Classical choice chooses already-proved existing
solutions; it is not a hypothesis claiming an unproved solution exists.

Nonvacuity: n=1, Hs(p)=norm p squared, u0=0, A0=A1=A2=0, E(k)=1/(k+2),
U_k=0 and u=0 satisfy all the mathematics, with C=0 and sigma the identity.
The derivative bound is nonnegative automatically; C>0 can be obtained by
increasing it. The n=0 exclusion follows the source's positive spatial dimension
and is used for the explicit viscosity sequence, not to conceal an inconsistent
hypothesis. This is an existence/uniqueness and convergence conclusion, not a
weak algebraic substitute for the source theorem.

Verdict: PASS
The note accurately states the explicitly restricted data-only theorem and both Lean targets. Its stronger premises are recorded and disclosed, and the source endpoint and solution-class properties are recoverable from the stated conclusions.

## Mechanical checks and scope

`mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported stale book output for `book/PDEBase/HamiltonJacobi/Vanishing-Viscosity-Cauchy-Existence.tex` and `book/PDEBase/Parabolic/Viscous-HJ-Global-Solution.tex`, and a stale `docs/ledger.csv`. These are generation inconsistencies, not additional mathematical premises; none was changed. The 450 unnoted upstream declarations are a project-wide informational count. 

No other system's comparison was read. This is a source/statement audit, not a fresh kernel replay. The compact-support, L-infinity duality, arbitrary Banach target and L-one weak compactness traps do not occur: the setting is finite-dimensional Euclidean calculus, and compactness here uses equicontinuity, not an L-one bound. No integration or division is present in these definition bodies.

## Expanded internal quantifier inventory

These rows separate the evaluation binders and domain hypotheses already described in the field rows. Lambda-bound dummy variables in function expressions carry only the displayed domain types.

| Binder or hypothesis | Classification |
|---|---|
| InitialDatum.bound0: y : Eucl n, universal evaluation point | source |
| InitialDatum.bound1: y : Eucl n, universal evaluation point | source |
| InitialDatum.bound2: y : Eucl n, universal evaluation point | source |
| Closed.smooth: t : real, universal slice time | standing |
| Closed.smooth: membership in its displayed time interval | standing |
| Closed.heat.x_smooth: t : real, universal slice time | standing |
| Closed.heat.x_smooth: membership in its displayed time interval | standing |
| Closed.heat.t_smooth: x : Eucl n, universal fixed spatial point | standing |
| Closed.heat.dx_cont: i : Fin n, universal coordinate index | typing |
| Closed.heat.dxx_cont: i : Fin n, first universal coordinate index | typing |
| Closed.heat.dxx_cont: j : Fin n, second universal coordinate index | typing |
| Closed.eq: p : Eucl n × real, universal space-time point | source |
| Closed.eq: p belongs to univ × (0,T) | source |
| Closed.bound0: x : Eucl n, universal spatial point | standing |
| Closed.bound0: t : real, universal time | standing |
| Closed.bound0: t belongs to [0,T] | standing |
| Closed.bound1: x : Eucl n, universal spatial point | standing |
| Closed.bound1: t : real, universal time | standing |
| Closed.bound1: t belongs to [0,T] | standing |
| Closed.bound2: x : Eucl n, universal spatial point | standing |
| Closed.bound2: t : real, universal time | standing |
| Closed.bound2: t belongs to [0,T] | standing |
| BoundedClassical.x_smooth: t : real, universal time | standing |
| BoundedClassical.x_smooth: t belongs to (0,T] | standing |
| BoundedClassical.t_smooth: x : Eucl n, universal spatial point | standing |
| BoundedClassical.bdd: C : real, existential value bound | typing |
| BoundedClassical.grad_bdd: G : real, existential gradient bound | typing |
| BoundedClassical.bdd: p : Eucl n × real, universal point | standing |
| BoundedClassical.bdd: p belongs to univ × [0,T] | standing |
| BoundedClassical.grad_bdd: p : Eucl n × real, universal point | standing |
| BoundedClassical.grad_bdd: p belongs to univ × (0,T] | standing |
| BoundedClassical.eq: p : Eucl n × real, universal point | standing |
| BoundedClassical.eq: p belongs to univ × (0,T] | standing |
| Nested solution epsilon = E k | typing |
| Nested solution lam = 0 | typing |
| Nested solution H(x,p) = Hs p | typing |
| Nested solution function = U k (or competitor v) | typing |
| Nested global datum = u0 | typing |
| Viscosity subsolution: t0 belongs to Ioi 0 | source |
| Viscosity supersolution: t0 belongs to Ioi 0 | source |

Validation: `mfg.py audit-form` accepted the comparison form, including its verdict and binder tables.
