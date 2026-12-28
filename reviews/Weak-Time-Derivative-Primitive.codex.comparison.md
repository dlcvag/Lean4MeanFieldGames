# Weak time derivative primitive: independent fidelity comparison

## Premises reconstructed before opening Lean or the challenge

There is no asserted printed source: `sources: []`, the project-lemma tag, and
the Fidelity section invoke plan.md section 7. The note was read to establish
this provenance; these premises are written before opening Lean or the challenge.
The auditing checkout has no local literature/ directory. Brezis Lemmas 8.1 and
8.2 are mentioned as related results, explicitly distinguished from these targets,
not claimed as their source; their shared-library citation is checked below.

For every real T>0, all real functions F and B integrable on (0,T), and every
real initial datum F0: if for every globally C1 real test zeta with zeta(T)=0
and derivative compactly supported inside (0,T) the identity
integral_(0,T)(zeta' F + zeta B) + zeta(0)F0 = 0 holds, then for Lebesgue-a.e.
s in (0,T), F(s)=F0+integral_(0,s) B. Tests may be nonzero at 0; their derivatives,
not the tests themselves, are supported in the open interval. Independently,
for all real F continuous on [0,T] and nonnegative a.e. on (0,T), every t in
[0,T] has F(t)>=0. All integrals use ordinary, unnormalized Lebesgue measure.
The primitive depends only on B and F0; there is no freely chosen constant.

## Binder inventory

These are source-free project lemmas. Substantive binders are classified under
the permission in plan.md section 7, justified by the independent proof below;
none is presented as a premise quoted from Brezis. No project-defined bundle
occurs in either target, so there are no hidden structure fields to inventory.

| Binder or hypothesis | Classification |
| --- | --- |
| ae_eq_primitive_of_weak: T : Real | ruled (plan.md section 7, project lemmas) |
| ae_eq_primitive_of_weak: hT, 0 < T | ruled (plan.md section 7, project lemmas) |
| ae_eq_primitive_of_weak: F : Real -> Real | ruled (plan.md section 7, project lemmas) |
| ae_eq_primitive_of_weak: B : Real -> Real | ruled (plan.md section 7, project lemmas) |
| ae_eq_primitive_of_weak: F0 : Real | ruled (plan.md section 7, project lemmas) |
| ae_eq_primitive_of_weak: hF, IntegrableOn F (0,T) | ruled (plan.md section 7, project lemmas) |
| ae_eq_primitive_of_weak: hB, IntegrableOn B (0,T) | ruled (plan.md section 7, project lemmas) |
| ae_eq_primitive_of_weak: h, weak identity for every admissible test | ruled (plan.md section 7, project lemmas) |
| h: zeta : Real -> Real, universally quantified | ruled (plan.md section 7, project lemmas) |
| h: ContDiff Real 1 zeta | ruled (plan.md section 7, project lemmas) |
| h: HasCompactSupport (deriv zeta) | ruled (plan.md section 7, project lemmas) |
| h: tsupport (deriv zeta) subset (0,T) | ruled (plan.md section 7, project lemmas) |
| h: zeta T = 0 | ruled (plan.md section 7, project lemmas) |
| h integral: s, real integration variable | typing |
| Primitive conclusion: s, Lebesgue-a.e. real time | ruled (plan.md section 7, project lemmas) |
| Primitive conclusion: s in (0,T), implication antecedent | ruled (plan.md section 7, project lemmas) |
| Primitive conclusion integral: r, real integration variable | typing |
| nonneg_of_ae_nonneg_of_continuousOn: T : Real | ruled (plan.md section 7, project lemmas) |
| nonneg_of_ae_nonneg_of_continuousOn: hT, 0 < T | ruled (plan.md section 7, project lemmas) |
| nonneg_of_ae_nonneg_of_continuousOn: F : Real -> Real | ruled (plan.md section 7, project lemmas) |
| nonneg_of_ae_nonneg_of_continuousOn: hc, ContinuousOn F [0,T] | ruled (plan.md section 7, project lemmas) |
| nonneg_of_ae_nonneg_of_continuousOn: hae, nonnegative a.e. on (0,T) | ruled (plan.md section 7, project lemmas) |
| hae: t, real time under restricted a.e. quantifier | typing |
| Nonnegativity conclusion: t, arbitrary real time | ruled (plan.md section 7, project lemmas) |
| Nonnegativity conclusion: t in [0,T] | ruled (plan.md section 7, project lemmas) |

## Source against note

The shared copy of literature/books/foundations/Brezis2011.pdf, printed pages
204–205, confirms the background reference. Lemma 8.1 assumes local L1 on an
open interval I and zero integral against derivatives of all compactly supported
C1 tests; its conclusion is a.e. constancy. Lemma 8.2 takes a locally L1 g and
an interior basepoint y0, constructs its oriented integral primitive, and proves
continuity and the weak identity against compactly supported C1 tests. Neither
fixes an initial value at an endpoint. The note correctly distinguishes them
from the present contract. The target itself is covered by the project-lemma
ruling rather than falsely attributed to either lemma. That background source
was checked after the target premises were recorded; it is not their source.

## Independent proof sketches

For the primitive theorem set R(s)=F0+integral_(0,s) B on [0,T]. It is absolutely
continuous, with derivative B a.e. For each smooth c compactly supported inside
(0,T), define zeta(s)=integral_T^s c on the whole line. Then zeta is C1,
zeta'=c, zeta(T)=0, and zeta(0)=-integral c. The support requirements hold on the
whole line, not merely for a restricted measure. Fubini on the triangle
0<r<s<T gives integral c(s) integral_(0,s) B = -integral zeta B. Substitute in
the assumed identity to obtain integral c(F-R)=0 for every such c. Since F-R
is locally integrable, the fundamental lemma gives F=R a.e. This derives the
full conclusion, including the prescribed constant F0. Conversely, integration
by parts for R gives exactly the assumed identity, including its plus sign on
the initial term and no terminal term because zeta(T)=0.

The test class is rich enough even though each derivative vanishes near the
endpoints. Smooth c with nonzero integral makes zeta(0) nonzero, so the initial
constant is detected. For example F=C, B=0 yields (F0-C)zeta(0)=0 and forces C=F0;
the hypothesis is not an interior weak-derivative identity that loses the datum.

For nonnegativity, suppose F(t0)<0 at t0 in [0,T]. Relative continuity provides
a neighborhood where F is negative. Its intersection with (0,T) contains an
interval of positive length, including when t0=0 or t0=T, since T>0. This
contradicts a.e. nonnegativity. The closed endpoints are genuinely established.
T=0 cannot be admitted in this second claim: F=-1 on {0} is continuous there,
and the a.e. hypothesis on the empty interval is automatic, while the conclusion
fails at 0. Thus positivity is meaningful, not an arbitrary endpoint omission.

## Note against Lean and challenge

lean/AnalysisBase/Sobolev/WeakTimeDerivativePrimitive.lean:108 has precisely
F, B integrable on the open interval, an arbitrary F0, and universal tests with
all four listed properties. `ContDiff Real 1` is C1, not analytic or smooth of
all orders. `HasCompactSupport (deriv zeta)` is supplemented by the necessary
`tsupport` containment; it does not mean support relative to restricted volume.
The conclusion's unrestricted a.e. quantifier followed by membership implication
is equivalent to a.e. equality for volume restricted to (0,T). It makes no claim
about the original F's endpoint values or its pointwise continuity.

The second signature at line 201 assumes continuity only on [0,T], has its a.e.
condition on (0,T), and concludes at every point of [0,T]. Both signatures match
Challenges/AnalysisBase/Sobolev/WeakTimeDerivativePrimitive.lean:21 and :31.
That challenge imports Mathlib only and does not reach the solution. There is
no weakening into an unrelated helper or hypothesis encoding the conclusion.
These auxiliary results are advertised as such, not as theorems of a paper.

Constants and witnesses: the only primitive is the explicit expression using
B and F0; T specifies the domain. No constant depending on F or a test function
is existentially selected. The exceptional null set may depend on F, B, F0 and
T, which is appropriate. No uniform exceptional set across different data is
asserted. The nonnegativity conclusion has no exceptional set.

## Definitions, junk values, readability and vacuity

Target definition body: PASS. The weak identity and primitive are written
explicitly with Mathlib operations, without a project predicate wrapper.
Carrier/type: PASS, real functions and ordinary Lebesgue measure.
Representative independence: PASS, changes on null sets do not change the
integrals or the a.e. conclusion. The continuous function in the second target
is a specified pointwise representative, exactly as required.
Characterization: PASS, the proof and converse identify the weak identity with
having the stated absolutely continuous representative. Arbitrary choice: PASS,
no Classical.choose or fallback initial value enters either signature.

The proof-only helper `timePrimitive` at line 33 is an oriented interval integral.
Its body, real-valued type, representative independence for integrable inputs,
and absence of arbitrary choice all pass for its use here: c is continuous and
compactly supported, so the interval integral exists for all finite endpoints.
It is not an extra premise or a project-defined bundle in the public statements.

Junk integrals are excluded: on [0,T] both zeta and zeta' are bounded by continuity;
their products with the assumed L1 functions are L1. Every primitive integral at
0<s<T is over a subset of (0,T) and is integrable by hB. C1 regularity makes
`deriv zeta` the actual derivative. There is no division and no fderiv fallback.
The sign-preservation theorem uses no integral at all.

Nonvacuity witnesses: T=1, F=B=0, F0=0 satisfy every admissible-test identity;
more substantively F=F0 constant and B=0 satisfy it by the fundamental theorem
of calculus, and F(s)=F0+s with B=1 satisfies it by integration by parts.
The second theorem admits F=1. These witnesses and the converse show that the
universal hypothesis is neither inconsistent nor confined to zero functions.

The targets are scalar, so no omitted Banach completeness is needed. They do not
claim L-infinity duality or weak sequential compactness of L1. Their use of
compact support includes the actual topological support condition. All premises
have familiar mathematical meanings; the setting is the one-dimensional calculus
setting prescribed by plan.md section 14.

## Mechanical checks and scope

`mfg.py coherence` reported that task WEAK-TIME-DERIVATIVE-PRIMITIVE points to an
empty note and names a different challenge, and warned that it remains open
despite the theorem being proved. These are task metadata issues; neither changes
the mathematical signatures or their fidelity. They need record maintenance
outside this statement audit. The run also reported the project-wide stale ledger
and 368 upstream declarations without notes. No zero-argument Prop warning was
emitted for this note, and the targets have no hidden project predicates.
No build or kernel replay was performed; this is a statement fidelity audit.

Verdict: PASS

Both project lemmas are mathematically correct, match their notes and independent
challenge statements, use genuine derivatives and integrals, and preserve the
initial datum and closed-endpoint sign conclusion. The background Brezis reference
is accurate and is not misrepresented as the source of these exact statements.
The task metadata warnings above are separate from this fidelity verdict.

Validation: `mfg.py audit-form` was run on this comparison and accepted its form.
