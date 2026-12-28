# Fidelity comparison: Viscous-HJ-Bounded-Classical-Solution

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

Tran refers to sufficiently smooth solutions with bounded gradient and cites
classical uniqueness. The note acknowledges that the book gives no named
uniqueness class and explicitly lists the class used here. The bounded class
and lambda extension have the recorded construction context in
`docs/TRAN2021_PLAN.md`, sections 14 and 16. This definition does not itself
claim uniqueness without assumptions on H and epsilon.

`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132` implements exactly the six numbered conditions. It has no hidden
bound on D²u, no derivative condition at t=0, and no initial-datum parameter.
The equation includes t=T and uses derivWithin on (0,T], as the note explicitly
states. The interval has a unique one-sided derivative at T whenever T>0.

## Binder and field inventory

Constructor `.mk` arguments are exactly the parameters and individual fields listed below; there is no additional constructor premise. Quantifiers inside fields are included explicitly.

| Binder or hypothesis | Classification |
|---|---|
| n : natural number, implicit except in Eucl | standing |
| epsilon : real parameter | source |
| lam : real zeroth-order coefficient | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026) |
| H : Eucl n → Eucl n → real | source |
| u : Eucl n × real → real | typing |
| T : real strip endpoint | typing |
| x_smooth: every t in (0,T], C² spatial slice | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| t_smooth: every x, C¹ time slice within (0,T] | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| cont: continuity of u on the closed strip | source |
| bdd: exists C : real, every p in the closed strip has abs u p ≤ C | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| grad_bdd: exists G : real, every p in the positive-time strip has norm gradient ≤ G | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| eq: every p in univ × (0,T], PDE with derivWithin | source |

## Definition verdicts

- Body: PASS, all six fields and the PDE signs agree with the note.
- Carrier/type: PASS. An ambient real-time function is restricted to the stated strip, and coefficients are parameters rather than existence assumptions.
- Representatives: PASS, there is no quotient; changing the extension outside [0,T] changes neither within derivatives nor the predicate.
- Characterization: PASS for precisely the listed bounded classical class. It does not assert all the additional joint derivative continuity of IsHeatRegular, and the note does not claim that it does.
- Arbitrary choice/junk: PASS. C² protects both spatial derivative operations, and C¹ within (0,T] protects derivWithin for T>0; the endpoint has UniqueDiffWithin because it is approached from below. There is no arbitrary selection of C or G in the definition.

Zero H and zero u witness the predicate with C=G=0. Nonnegative/positive T
is not a missing hypothesis of a definition: T<0 is an empty-strip case, and T=0
retains just the initial slice continuity and value bound. All stated applications
use T>0. Values of C and G may depend on the strip and the particular solution;
there is no claim here of viscosity-independent bounds. The inclusion of the
upper endpoint is meaningful and not made vacuous by a junk ambient derivative.
No coercivity or smoothness of H is hidden in this solution predicate.

Verdict: PASS
The note accurately describes the bounded classical predicate, including its one-sided endpoint convention and its weaker spatial regularity requirements than the closed class.

## Mechanical checks and scope

`mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported stale book output for `book/PDEBase/HamiltonJacobi/Vanishing-Viscosity-Cauchy-Existence.tex` and `book/PDEBase/Parabolic/Viscous-HJ-Global-Solution.tex`, and a stale `docs/ledger.csv`. These are generation inconsistencies, not additional mathematical premises; none was changed. The 450 unnoted upstream declarations are a project-wide informational count. 

No other system's comparison was read. This is a source/statement audit, not a fresh kernel replay. The compact-support, L-infinity duality, arbitrary Banach target and L-one weak compactness traps do not occur: the setting is finite-dimensional Euclidean calculus, and compactness here uses equicontinuity, not an L-one bound. No integration or division is present in these definition bodies.

## Expanded internal quantifier inventory

These rows separate the evaluation binders and domain hypotheses already described in the field rows. Lambda-bound dummy variables in function expressions carry only the displayed domain types.

| Binder or hypothesis | Classification |
|---|---|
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

Validation: `mfg.py audit-form` accepted the comparison form, including its verdict and binder tables.
