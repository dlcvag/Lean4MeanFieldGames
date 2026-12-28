# Fidelity comparison: Viscous-HJ-Global-Solution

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

The source specifies the Cauchy equation at every positive time with initial trace
u0. The note explicitly specifies a project classical regularity class and stripwise
bounds, and records the added lambda term. The recorded construction works in
bounded two-derivative spaces (`docs/TRAN2021_PLAN.md`, section 14). This is an
explicit class, not a claim that Tran named this bundle.

`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:125` has exactly `init` and `closed`. Every positive time lies in the
interior of some [0,T], so requiring the closed solution PDE on (0,T) loses no
global positive time. The nesting ∀T>0, ∃A0,A1,A2 allows growth with T, as the
note says. The ambient domain is a convenience: time derivatives in closed
solutions are ambient only at 0<t<T; at the upper endpoint the regularity field
uses derivWithin. Nothing reads the negative-time extension.

## Binder and field inventory

Constructor `.mk` arguments are exactly the parameters and individual fields listed below; there is no additional constructor premise. Quantifiers inside fields are included explicitly.

| Binder or hypothesis | Classification |
|---|---|
| n : natural number, implicit except in Eucl | standing |
| epsilon : real parameter | source |
| lam : real zeroth-order coefficient | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026) |
| H : Eucl n → Eucl n → real | source |
| u : Eucl n × real → real | typing |
| u0 : Eucl n → real | source |
| init: every x, u(x,0)=u0(x) | source |
| closed: every T : real with 0<T, exists A0,A1,A2 and a closed solution | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| T : real strip endpoint | typing |
| A0 : real value bound | typing |
| A1 : real first derivative bound | typing |
| A2 : real second derivative bound | typing |
| heat : IsHeatRegular T u (fields expanded below) | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| smooth: every t in [0,T], C² spatial slice | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| eq: every p=(x,t) in univ × (0,T), the classical PDE | source |
| dx1_cont: continuity of dx1 on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| dx2_cont: continuity of dx2 on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| bound0: every x and every t in [0,T], norm u ≤ A0 | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| bound1: every x and every t in [0,T], norm dx1 ≤ A1 | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| bound2: every x and every t in [0,T], norm dx2 ≤ A2 | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| heat.x_smooth: every t in (0,T], C² spatial slice | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| heat.t_smooth: every x, C¹ time slice within (0,T] | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| heat.dx_cont: every i : Fin n, joint continuity of first coordinate derivative | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| heat.dxx_cont: every i and j : Fin n, joint continuity of second coordinate derivative | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| heat.dt_cont: joint continuity of the within time derivative | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |
| heat.cont: continuity on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, stages 2–3; plan.md, section 7, explicit restricted statements) |

## Definition verdicts

- Body: PASS. Initial equality and the quantified strip predicate match the Statement.
- Carrier/type: PASS. The unrestricted real parameters define an equation; positive viscosity and nonnegative lambda are hypotheses of existence results, not needed to define its solutions.
- Representatives: PASS. Two ambient functions agreeing for t≥0 satisfy exactly the same predicate. Local derivatives at t>0 and derivatives within the strip are unchanged.
- Characterization: PASS for the stated classical class with bounded spatial derivatives on each finite strip. This is stronger regularity than merely being a continuous viscosity solution, a distinction the note makes.
- Arbitrary choice/junk: PASS. No numerical bound is selected as part of a function definition. Spatial derivatives are protected by smooth, and ambient time derivatives by t_smooth at interior points.

The IsClosedHJSolution and IsHeatRegular fields are all expanded in the table.
They contain no fixed Prop theorem assumption. Bounds are qualitative and may
depend on u, H, epsilon, lambda and T; no uniform-in-T conclusion is smuggled in.
For H=0, u0=0, u=0, every epsilon and lambda works with zero bounds.
For lambda=0 and constant H=c, u=-ct is a nonstationary witness with A0=abs(c)T.
In particular the definition does not incorrectly demand a global value bound
for all times. The sinusoidal example also solves the equation and admits finite
strip bounds. The unqualified derivative shorthand in the separate closed-solution
note needs correction (see this audit's companion), but this note invokes that
bundle only where its C² conditions protect the derivatives.

Verdict: PASS
The global class, quantifiers and dependence of the strip bounds agree with the note and the explicitly specified construction class.

## Mechanical checks and scope

`mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported stale book output for `book/PDEBase/HamiltonJacobi/Vanishing-Viscosity-Cauchy-Existence.tex` and `book/PDEBase/Parabolic/Viscous-HJ-Global-Solution.tex`, and a stale `docs/ledger.csv`. These are generation inconsistencies, not additional mathematical premises; none was changed. The 450 unnoted upstream declarations are a project-wide informational count. 

No other system's comparison was read. This is a source/statement audit, not a fresh kernel replay. The compact-support, L-infinity duality, arbitrary Banach target and L-one weak compactness traps do not occur: the setting is finite-dimensional Euclidean calculus, and compactness here uses equicontinuity, not an L-one bound. No integration or division is present in these definition bodies.

## Expanded internal quantifier inventory

These rows separate the evaluation binders and domain hypotheses already described in the field rows. Lambda-bound dummy variables in function expressions carry only the displayed domain types.

| Binder or hypothesis | Classification |
|---|---|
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

Validation: `mfg.py audit-form` accepted the comparison form, including its verdict and binder tables.
