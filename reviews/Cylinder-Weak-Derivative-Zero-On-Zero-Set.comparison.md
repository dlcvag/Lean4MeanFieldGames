# Fidelity comparison: Cylinder-Weak-Derivative-Zero-On-Zero-Set

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before reading the note statement or Lean

The citation metadata identifies Evans and Gariepy, Measure Theory and Fine
Properties of Functions, revised edition (2015), available as
`literature/books/foundations/EvansGariepy2015.pdf`. I read chapter 4,
Definition 4.1 (printed p. 143), Definition 4.2 (p. 144), and Theorem 4.4
and its proof (pp. 153-155), before opening the note body or Lean.
Throughout that chapter U is an arbitrary open subset of R^n. A real-valued
function f has weak partial derivative g_i when f and g_i are locally L1
and integral(f partial_i phi) = -integral(g_i phi) for every C_c^1(U)
test phi. Functions are actual representatives; identities of derivatives
hold almost everywhere. W^(1,p)(U) requires f and each partial derivative
in Lp. Theorem 4.4 is stated for every 1 <= p < infinity and every
f in W^(1,p)(U). Part (iii) gives derivatives of f^+, f^-, |f|: respectively
1_(f>0) Df, -1_(f<0) Df, and the signed derivative with zero on {f=0}.
Part (iv) gives Df=0 almost everywhere on {f=0}. There are no smoothness,
boundary-trace, or extra integrability premises hidden in that theorem.
The maximum formula follows from max(f,g)=g+(f-g)^+. It is a consequence,
not the literal wording of Theorem 4.4. The source has Euclidean domains
and all partial derivatives, not a time-torus cylinder with one derivative.
For the cylinder and directional extension, periodic local charts and
one-dimensional Sobolev sections must supply the justification.

Brezis, Functional Analysis, Sobolev Spaces and Partial Differential
Equations, `literature/books/foundations/Brezis2011.pdf`, Proposition 9.5,
printed p. 270, supplies the smooth bounded-derivative chain rule for every
1 <= p <= infinity. Its p=infinity proof first works locally in finite p.
The positive-part formula itself follows by smooth approximants to max(r,0)
and dominated convergence. No conclusion includes a numerical constant or
an existential witness whose allowed dependencies need to be restricted.

## Source against note; note against Lean

Verdict: PASS

The pointwise implication inside an almost-everywhere quantifier matches the
source's locality assertion; no everywhere equality is claimed. Time and
spatial derivative quantifiers are separate, so no complete weak gradient is
silently assumed. The note correctly discloses global L1 for the cylinder
predicate in contrast with the local form of the Euclidean fact. Strictly,
printed Theorem 4.4(iv) is stated in W^(1,p) for finite p; its local W^(1,1)
version cited in the prose follows immediately by localization. This does
not change the claimed cylinder conclusion. Production and challenge have
identical binders and conjunctions. There are no existential witnesses or
numerical constants, and thus no prohibited dependence.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : Nat` | ruled | Concrete torus dimension, including d=0, in the adopted D3 cylinder model; docs/SPEC_CHANGES.md, 3 November 2026. |
| `T : Real` | ruled | Finite time interval in the same D3 model; T<=0 is explicitly allowed and gives the zero measure. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `f : Real x UnitAddTorus (Fin d) -> Real` | ruled | Actual measurable-up-to-null-sets representative in the D3 cylinder model. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `g` quantified separately in the time conclusion | ruled | Any candidate time derivative on the D3 cylinder. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `HasWeakTimeDeriv f g` in the time conclusion | source | Weak differentiation hypothesis of source locality, expanded below. |
| `i : Fin d` in the spatial conclusion | source | Every spatial coordinate. |
| `g` quantified separately in the spatial conclusion | ruled | Any candidate derivative in direction i on the D3 cylinder. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `HasWeakSpaceDeriv i f g` in the spatial conclusion | source | The directional weak differentiation premise. |
| `Integrable f cylinderMeasure` in each derivative hypothesis | ruled | Global-L1 D3 model, docs/SPEC_CHANGES.md, 3 November 2026; the note explicitly names this difference from local Sobolev theory. |
| `Integrable g cylinderMeasure` in each derivative hypothesis | ruled | The same D3 global-L1 derivative field. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| Universal test-pairing identity in each derivative hypothesis | source | Distributional derivative definition, with the D3 test class. |
| `phi : C1PeriodicTest d` in each derivative pairing | ruled | D3 test class, docs/SPEC_CHANGES.md, 3 November 2026. |
| `phi.toFun : Real x EuclideanSpace Real (Fin d) -> Real` | typing | Real function carrying a cylinder test. |
| `phi.contDiff : ContDiff Real 1 phi.toFun` | standing | Classical C1 test functions as in source Definition 4.1. |
| `phi.periodic : forall t, IsPeriodic (fun x => phi(t,x))` | ruled | Spatial periodicity in D3; docs/SPEC_CHANGES.md, 3 November 2026. |
| `t : Real` inside `phi.periodic` | typing | Time parameter in the periodicity field. |
| `k : Fin d -> Int` inside `IsPeriodic` | typing | Every integer-lattice shift is tested. |
| `x : EuclideanSpace Real (Fin d)` inside `IsPeriodic` | typing | Every base point is tested. |
| `phi.InteriorTime T` in the time pairing | ruled | Exactly the adopted D3 time-test class; docs/SPEC_CHANGES.md, 3 November 2026. |
| `phi.VanishesAt 0 : forall x, phi(0,x)=0` | ruled | Zero initial face for the test, not for f; D3, same SPEC_CHANGES entry. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `phi.VanishesAt T : forall x, phi(T,x)=0` | ruled | Zero terminal face for the test, not for f; D3, same SPEC_CHANGES entry. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `x` in each `VanishesAt` predicate | typing | All spatial points on the specified face. |
| `z` in each almost-everywhere conclusion | source | Almost every point, as in Theorem 4.4(iv). |
| `f z = 0` inside each almost-everywhere implication | source | Restriction to the zero level set, not an extra global hypothesis. |

## Definitions, extensions, and independent proof check

The source uses Euclidean domains. The adopted cylinder setting is a recorded
ruling: `docs/SPEC_CHANGES.md`, entry “3 November 2026: torus, cylinder and BV
definitions, decisions D1–D4”, and decision D3 in `pending_decisions.md`.
The cylinder is the actual product of restricted Lebesgue measure on (0,T)
and normalized Haar measure on the unit torus. `HasWeakTimeDeriv` and
`HasWeakSpaceDeriv` each include BOTH integrability conjuncts and the full
integration-by-parts identity. They do not assume a truncation theorem or
hide an additional coercivity/regularity hypothesis.

Here is an independent justification for the directional cylinder statement.
For T>0, use tensor tests localized in time and a periodic coordinate chart.
Fubini and the distributional identity give, for almost every transverse
coordinate, a one-dimensional W^(1,1) section whose derivative is the
corresponding section of g. The absolutely continuous representative of that
section has positive-part derivative 1_(f>0)g almost everywhere. This can also
be obtained with smooth approximants F_epsilon of the positive part, with
F_epsilon(0)=0, |F_epsilon(s)|<=|s|, |F'_epsilon|<=1, and
F'_epsilon(s)->1_(s>0); the smooth chain rule and dominated convergence pass
the test pairing to the limit. Both the values and proposed derivatives are
bounded in absolute value by |f| and |g|. Thus they are globally integrable,
and Fubini recovers the cylinder identity. Negative parts follow by negation,
and absolute values by addition. Time tests with zero faces follow by
integration by parts on the absolutely continuous sections; the boundary
terms are zero. Spatial tests require no time-face condition, since temporal
cutoffs introduce no spatial derivative and may be removed by dominated
convergence. This proves the extension under the adopted model; it does not
require all the other weak partial derivatives to exist.

Definition bodies and carriers are faithful to that model. The C1 test
bundle has exactly its real-valued function, C1 regularity, and integer-lattice
periodicity; no other field. The time subclass imposes vanishing at t=0 and
t=T, not compact support or a zero trace for f. This class includes the usual
compactly supported interior tests and is equivalent under global L1 control
by the section argument above. The selected half-open torus representative
is immaterial: a periodic C1 function and each of its derivatives have equal
values on integer translates. `fderiv` is applied only to the globally C1
test, so it has its genuine derivative value. Test values and derivatives
are bounded on the compact closed time interval and torus. Consequently
all products in the integration-by-parts formulas are integrable; no Bochner
integral's zero fallback is being used. There is no division in the targets.
The indicators and the conclusions respect changes on null sets.

## Mechanical warnings and scope of verification

The root auditor ran `python3 tools/mfg.py coherence` without `--write`.
It printed no warning for this statement or its definition closure, including
no nullary Prop warning. It exited 1 only because the built book and status
editions are stale; its three task-status warnings concern unrelated GPSM
notes, and its upstream-note count is global. This check used existing
exported evidence; I did not rebuild Lean or claim a new kernel check.
I inspected the production declaration, the independently stated challenge,
and the specification bodies. I read no other auditor's comparison and
no audit fixture. All verification here is fidelity review, not an approval
record.

## Locality proof, vacuity, and known traps

For either direction, write f=f^+-f^-. The positive/negative-part formulas
show that the derivative is 1_(f>0)g+1_(f<0)g. Distributional uniqueness of
L1 weak derivatives gives equality with g almost everywhere, and on {f=0}
the displayed expression is zero. This is a full proof of the stronger
single-direction version used here, justified under the adopted D3 model.
For T=1, f=g=0 is a nonempty-domain witness; smooth sign-changing periodic
functions also satisfy the assumptions and illustrate the nontrivial null-set
qualification. No claim is made for a completely arbitrary f without a
weak derivative: the conclusion correctly quantifies conditionally over g.
T<=0 and the absence of spatial directions at d=0 are harmless boundary cases.
The derivative predicate prevents junk integrals and the actual C1 tests
prevent junk fderiv values. The known compact support, L-infinity duality,
vector-target and L1 compactness traps are absent. The statement is readable
as ordinary directional Sobolev locality and does not replace it with a
weaker lemma.
