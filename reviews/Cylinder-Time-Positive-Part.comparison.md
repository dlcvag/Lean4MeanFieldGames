# Fidelity comparison: Cylinder-Time-Positive-Part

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

The note states the directional cylinder result with the genuine weak-derivative
predicate and identifies the concrete periodic cylinder specialization. Its
three formulas match Evans–Gariepy 4.4(iii), including the zero value on the
zero level set. The source's additional Brezis reference supplies the smooth
chain-rule input, rather than itself being a nonsmooth positive-part theorem.
The D3 ruling supplies the global-L1 cylinder representation, and the proof
sketch below verifies the directional extension. The note and the production
statement agree exactly with the corresponding challenge: all three conclusions
are conjoined, the derivative sign for the negative part is minus g, and
no trace condition on f is inserted. There is no p binder to omit an endpoint;
this L1 derivative result applies to all Lp cylinder graphs with 1<=p<=infinity.
No constants or selected witnesses occur in the conclusion.

The time-specific citation is Brezis Corollary 8.11, printed pp. 215-216,
which I checked after identifying that precise locator in the note. It assumes
u in W^(1,p)(I), 1<=p<=infinity, G in C1 and G(0)=0 (the latter unnecessary
on bounded I), and gives the classical composition derivative. The earlier
source-first reconstruction of Evans–Gariepy already determines the target's
premises and formulas; Corollary 8.11 is consistent supporting evidence.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : Nat` | ruled | Concrete torus dimension, including d=0, in the adopted D3 cylinder model; docs/SPEC_CHANGES.md, 3 November 2026. |
| `T : Real` | ruled | Finite time interval in the same D3 model; T<=0 is explicitly allowed and gives the zero measure. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `f : Real x UnitAddTorus (Fin d) -> Real` | ruled | Actual measurable-up-to-null-sets representative in the D3 cylinder model. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `g : Real x UnitAddTorus (Fin d) -> Real` | ruled | Candidate directional derivative in the D3 model. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `hfg : HasWeakD f g` (`D` is the named direction) | source | Genuine weak-derivative hypothesis; its expanded components follow. |
| `hfg.1 : Integrable f cylinderMeasure` | ruled | Global L1 in adopted D3 rather than merely local L1; docs/SPEC_CHANGES.md, 3 November 2026. |
| `hfg.2.1 : Integrable g cylinderMeasure` | ruled | Global L1 of the derivative in D3; same recorded entry. Reference: docs/SPEC_CHANGES.md, 3 November 2026, D3. |
| `hfg.2.2 : forall admissible phi, integral(g phi) = -integral(f Dphi)` | source | Source Definition 4.1, with the ruled cylinder test class. |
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
| `z` in each concluded positive/negative/absolute-value function | typing | Pointwise definition of each function and derivative. |
| Integrability of each of the three concluded functions | source | Positive part, negative part and absolute value remain integrable. |
| Integrability of each of the three concluded derivatives | source | Indicator multiplication preserves integrability. |
| The three concluded test-pairing identities, with the test fields expanded above | source | The derivative formulas of Theorem 4.4(iii). |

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

## Vacuity, readability, and known traps

For T=1, f identically 1 and g identically 0 satisfy the hypothesis; the
positive part remains 1 and the other formulas are substantive. Smooth
periodic nonconstant f gives further examples. At T<=0 the domain is empty
and the triviality is explicitly acknowledged in the note; it is not a
restriction that makes the positive-time theorem vacuous. In the spatial
statement, no `i : Fin 0` exists when d=0, exactly as there are no spatial
directions. Every hypothesis reads as ordinary L1 weak differentiation.
This is the actual nonsmooth chain-rule conclusion, not merely a bound or
an assumed chain rule. No compact-support-on-a-restricted-measure error,
L-infinity duality identification, vector-target assumption, or L1 weak
compactness claim occurs.
