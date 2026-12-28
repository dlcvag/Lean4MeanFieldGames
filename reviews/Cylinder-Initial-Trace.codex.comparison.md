# Cylinder initial trace — independent Codex comparison

## Source premises, recorded before opening the Lean

Source: Evans, *Partial Differential Equations*, second edition (2010),
§5.9.2, printed pp. 301–302, especially Theorem 2, p. 302. Checked in
`literature/books/foundations/Evans2010.pdf`,
PDF pages 316–317. The bibliography key `evansPartialDifferentialEquations2010`
identifies this edition. The theorem page was also rendered and visually checked:
the exponent range really is 1 ≤ p ≤ infinity (the extracted text loses ≤ signs).

Process disclosure: locating the citation exposed the note's Statement and Fidelity
before this source reconstruction. No Lean or challenge had been opened at this
point. Thus the stricter requested source-before-note order was not fully met.
No other system's comparison or seeded-test fixture was consulted.

The source first fixes an arbitrary real Banach space X. Time ranges over a finite
interval [0,T], with T > 0 implicit in the interval convention. For every exponent
1 ≤ p ≤ infinity, Lp(0,T;X) consists of strongly measurable X-valued functions with
finite Bochner Lp norm (essential supremum at infinity), identified almost everywhere.
For u,v in L1, v is the weak time derivative of u if, for every real smooth test
function compactly supported INSIDE (0,T), the Bochner integrals satisfy
integral phi' u = - integral phi v. W1p consists of u in Lp with this weak derivative
also in Lp. Its norm is the p-power sum norm of u and u' for finite p, and the
essential supremum of their pointwise norm sum for p = infinity.

For EVERY such u, Theorem 2 supplies a version continuous on [0,T], equal to u
almost everywhere in time; for EVERY 0 ≤ s ≤ t ≤ T this version satisfies
u(t) = u(s) + integral_s^t u'(r) dr. Its supremum norm is bounded by C times the
W1p norm, where C depends only on T. The source has no spatial dimension, torus,
spatial derivatives, prescribed endpoint values, or arbitrary selected trace.
Continuity and almost-everywhere agreement uniquely determine the version when
T > 0. In particular its initial value is determined by the equivalence class.
Averaging the fundamental theorem yields
u(0) = T^(-1) integral_0^T [u(t) - integral_0^t u'(r) dr] dt.
The source does not separately define the project's scalar reconstruction helpers.

## Verdict

Verdict: PASS — the six definitions implement the stated cylinder initial trace on T > 0, 1 ≤ p ≤ infinity. The representative is characterized, the fallback is unreachable on that domain, and the disclosed changes from Evans are justified below. This is a mathematical fidelity verdict, subject to the process disclosure above and the unavailable mechanical coherence check below; it is not a claim that a build or audit recording ran.

## Source against note

The source citation, theorem number, page, exponent endpoints, continuity, increment
identity and constant dependence are correct. The note's Fidelity explicitly distinguishes
Bochner time functions from product-measure classes, the test class, graph norm,
spatial derivatives and explicit constant. Its title and Statement name the cylinder
restriction. It does not claim to formalize Evans's theorem for arbitrary Banach X.

The cylinder setting is recorded in `pending_decisions.md`, D1 and D3, and allowed
by `plan.md` section 14. The move of the five helper definitions and introduction of
the guarded initial slice are recorded in `docs/SPEC_CHANGES.md`, 4 December 2026.
That entry attributes the move to R14. R14 itself is not present in this worktree's
`pending_decisions.md`; the SPEC_CHANGES entry is the checked record used here.
This is a documentation cross-reference issue, not an additional mathematical premise.

For finite p, the time-value and time-derivative pair corresponds by Fubini to
Bochner Lp(0,T;Lp(torus)); the additional spatial derivatives restrict the input
class. At infinity, a general product L-infinity derivative need not be a strongly
measurable L-infinity-valued curve. The note correctly avoids claiming otherwise.
Its scalar construction and direct Lipschitz estimate cover that endpoint; they
need no assertion that the dual of L-infinity is L1, and no Radon–Nikodym property
of L-infinity. This is a disclosed cylinder adaptation, with the independent proof
sketch below. No endpoint has been silently excluded.

The norm formula quoted from Evans in the Fidelity paragraph is the finite-p
branch; Evans's infinity branch is the essential supremum of the sum of norms.
The note's own infinity norm and bound are nevertheless stated unambiguously:
the graph maximum norm and exponent convention 1/infinity = 0.

## Binder and bundled-hypothesis inventory

Rows name every argument of the six selected definitions separately, including
implicit arguments. Repeated mathematical parameters have separate occurrences.
Subsequent rows expand the project's graph and test bundles, rather than treating
`u : SobolevGraph` as a black box. Helper definitions are total on a larger type;
trace assertions are only made under the Statement's T > 0 and p ≥ 1.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `SpatialLp`: `d : ℕ` | ruled (pending_decisions.md, D1; plan.md section 14) | Dimension of the concrete unit torus, including dimension zero. |
| `SpatialLp`: `p : ℝ≥0∞` | source | Exponent parameter; the trace's mathematical range is 1 ≤ p ≤ infinity. The abbreviation also exists for other p without making a Banach assertion. |
| `scalarTerminalPrimitive`: implicit `d : ℕ` | ruled (pending_decisions.md, D1 and D3) | Cylinder dimension. |
| `scalarTerminalPrimitive`: `T : ℝ` | standing | Final time parameter; the trace application uses positive finite T. |
| `scalarTerminalPrimitive`: `g : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026; plan.md section 14) | Scalar representative of the derivative; unrestricted helper argument, interpreted as the weak derivative in the trace. |
| `scalarTerminalPrimitive`: `z : ℝ × UnitAddTorus (Fin d)` | typing | Evaluation argument (t,x), not an extra integrability premise. |
| `timeMean`: implicit `d : ℕ` | ruled (pending_decisions.md, D1 and D3) | Cylinder dimension. |
| `timeMean`: `T : ℝ` | standing | Interval length parameter. |
| `timeMean`: `f : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026) | Input to the scalar averaging operation; instantiated with f minus P. |
| `timeMean`: `x : UnitAddTorus (Fin d)` | typing | Spatial evaluation argument. |
| `terminalTraceFun`: implicit `d : ℕ` | ruled (pending_decisions.md, D1 and D3) | Cylinder dimension. |
| `terminalTraceFun`: `T : ℝ` | standing | Terminal time parameter. |
| `terminalTraceFun`: `f : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026; plan.md section 14) | Value representative in the scalar construction. |
| `terminalTraceFun`: `g : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026; plan.md section 14) | Time-derivative representative in the scalar construction. |
| `terminalTraceFun`: `x : UnitAddTorus (Fin d)` | typing | Spatial evaluation argument. |
| `canonicalRep`: implicit `d : ℕ` | ruled (pending_decisions.md, D1 and D3) | Cylinder dimension. |
| `canonicalRep`: `T : ℝ` | standing | Terminal time parameter. |
| `canonicalRep`: `f : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026; plan.md section 14) | Value representative. |
| `canonicalRep`: `g : ℝ × UnitAddTorus (Fin d) → ℝ` | ruled (docs/SPEC_CHANGES.md, 4 December 2026; plan.md section 14) | Derivative representative. |
| `canonicalRep`: `z : ℝ × UnitAddTorus (Fin d)` | typing | Evaluation argument (t,x). Only times in [0,T] have a class-invariant trace interpretation. |
| `initialSlice`: implicit `d : ℕ` | ruled (pending_decisions.md, D1 and D3) | Dimension of the cylinder graph and spatial target. |
| `initialSlice`: implicit `T : ℝ` | standing | Time interval parameter. |
| `initialSlice`: implicit `p : ℝ≥0∞` | source | Same exponent for the value, derivative and spatial trace. |
| `initialSlice`: `[Fact (1 ≤ p)]`, including its `out` proof | source | Precisely the source's lower exponent bound; infinity is included. |
| `initialSlice`: `u : SobolevGraph d T p` | ruled (pending_decisions.md, D3; plan.md section 7, restricted statements) | Cylinder W1p input, explicitly disclosed in the note. Expanded below. |
| Statement: `0 < T` | standing | Nondegenerate finite time interval. Not an argument of the total definition; an explicit premise of its trace interpretation and identification theorem. |
| Statement: `f` represents `u.1 none` almost everywhere | typing | Representation of the native value Lp class, not pointwise endpoint data. |
| Statement: `g` represents `u.1 (some none)` almost everywhere | typing | Representation of the native derivative Lp class. |
| `SobolevGraph` subtype field `u.val : Jet d T p` | ruled (pending_decisions.md, D3) | Finite tuple of value and derivative Lp classes. |
| `Jet`: value coordinate `u.val none : CylinderLp d T p` | source | Lp membership of u, in the ruled cylinder realization. |
| `Jet`: time coordinate `u.val (some none) : CylinderLp d T p` | source | Lp membership of the weak time derivative. |
| `Jet`: each spatial coordinate `u.val (some (some i)) : CylinderLp d T p`, for every `i : Fin d` | ruled (pending_decisions.md, D3; plan.md section 7, restricted statements) | Additional spatial derivative regularity, disclosed as part of the cylinder Sobolev graph. |
| `SobolevGraph` subtype field `u.property : u.val ∈ weakGraph d T p` | ruled (pending_decisions.md, D3) | All weak derivative residuals vanish; expanded in the following rows. |
| `weakGraph`: every direction `i : Option (Fin d)` | typing | `none` is time, `some j` is spatial direction j; finite coordinate indexing. |
| `weakGraph`: every admissible `φ : C1PeriodicTest d` | ruled (pending_decisions.md, D3) | Universal tests, not an existentially selected or empty test family. |
| `C1PeriodicTest.toFun` | ruled (pending_decisions.md, D3) | Real function on time times Euclidean space. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | ruled (pending_decisions.md, D3) | Global C1 regularity, guaranteeing genuine classical test derivatives. |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t,x))` | ruled (pending_decisions.md, D1 and D3) | Spatial periodicity at every real time t. |
| `IsPeriodic`: every integer lattice vector `k : Fin d → ℤ` | ruled (pending_decisions.md, D1) | All unit-lattice translations. |
| `IsPeriodic`: every Euclidean point `x` | typing | Point at which translation invariance is evaluated. |
| `IsPeriodic` equality `φ(t,x+k) = φ(t,x)` | ruled (pending_decisions.md, D1) | Genuine spatial torus convention. |
| Admissible test subtype field `i = none → φ.InteriorTime T` | ruled (pending_decisions.md, D3) | Only time tests must vanish at both time faces. |
| `InteriorTime` first conjunct: `φ.VanishesAt 0` | ruled (pending_decisions.md, D3) | Test vanishes at the initial face, not u. |
| `InteriorTime` second conjunct: `φ.VanishesAt T` | ruled (pending_decisions.md, D3) | Test vanishes at the terminal face, not u. |
| `VanishesAt`: every spatial `x`, `φ(s,x) = 0` | ruled (pending_decisions.md, D3) | Zero trace of the test at the specified face. |
| Graph time equation: integral g φ = minus integral f ∂tφ | ruled (pending_decisions.md, D3; plan.md section 14) | Scalar cylinder weak time derivative, equivalent to the relevant distributional equation. |
| Graph spatial equation for each `j : Fin d`: integral gj φ = minus integral f ∂jφ | ruled (pending_decisions.md, D3; plan.md section 7, restricted statements) | Periodic spatial weak derivative requirement. |
| Expanded `HasWeakTimeDeriv`: `Integrable f` | source | Source requires integrable value; here it follows from Lp on the finite cylinder. |
| Expanded `HasWeakTimeDeriv`: `Integrable g` | source | Source requires integrable weak derivative; follows from the same finite-measure fact. |
| Expanded `HasWeakSpaceDeriv`: `Integrable f` | ruled (pending_decisions.md, D3) | Redundant consequence of cylinder Lp membership. |
| Expanded `HasWeakSpaceDeriv`: `Integrable gj` for each j | ruled (pending_decisions.md, D3) | Redundant integrability of spatial derivatives. |
| Submodule's zero/addition/scalar-closure proof fields | typing | Constructed by intersections of kernels; no extra assumptions on u are hidden here. |
| Cylinder measure: restricted Lebesgue on (0,T), product spatial Haar probability | ruled (pending_decisions.md, D1 and D3) | Not normalized in time; mass T when T > 0. |
| `torusSection`/`Cell`: coordinates in (0,1] | ruled (pending_decisions.md, D1) | Deterministic measurable coordinate representative; periodic tests remove dependence on lattice representative. |
| `initialSlice` local branch proof `h : MemLp (fun x => canonicalRep ... (0,x)) p (torusMeasure d)` | typing | Dependent-if proof used by `toLp`; not a caller-supplied hypothesis. Proved unconditionally for graph inputs with T ≥ 0 by the named production theorem. |

The auxiliary parameters d,T,p in `CylinderLp`, `Jet`, `weakGraph`, `SobolevGraph`,
`cylinderMeasure`, `torusMeasure`, and the test definitions are the same parameters
listed above, not extra independently chosen hypotheses. The carrier scalar field
is ℝ, matching Evans's real setting. Mathlib's native Lp provides equivalence
classes and finite Lp norm; the project adds no hidden target-space structure.
The output `SpatialLp` is a Banach space in the stated exponent range.

## Independent proof sketch for the cylinder adaptation

Take T > 0, p ≥ 1 and f,g in product Lp satisfying the time weak equation.
Finite measure implies L1. Fubini supplies integrable time sections for almost
every spatial point. Set P(t,x) = -integral_t^T g(r,x) dr on [0,T]. It is scalar
absolutely continuous in t for almost every x, has weak time derivative g, and
satisfies the time weak equation by integration by parts against zero-face tests.
Thus w = f-P has zero weak time derivative.

For smooth periodic ψ(x) and smooth compactly supported η(t), separated tests
show that the distributional time derivative of the scalar pairing of w with ψ
vanishes. Equivalently, test against antiderivatives of mean-zero time profiles;
these vanish at both faces. Spatial test separation and Fubini then yield
w(t,x) = T^(-1) integral_0^T w(r,x) dr almost everywhere on the cylinder.
This proves f = R almost everywhere, without assuming the intended trace as a
hypothesis. Smooth time tests supported inside (0,T) are present in the C1 test
family, so its zero-face formulation is not vacuous or missing interior tests.
Conversely scalar time integration by parts handles all its C1 zero-face tests.

For s,t in [0,T], Minkowski and time Hölder give
norm_Lp(integral_s^t g(r,.) dr) ≤ |t-s|^(1-1/p) norm_Lp(Q)(g).
At infinity this follows directly from an essential pointwise bound and Fubini,
without any Bochner measurability of a curve in L-infinity. At p=1, continuity
follows from the stronger bound by integral between s and t of
integral_torus |g(r,x)| dx; that time function is L1. The exponent-zero estimate
alone would NOT establish continuity, and the Lean proof correctly uses this
stronger estimate in its p=1 branch.

Also norm_Lp(Q)(P) ≤ T norm_Lp(Q)(g), while the spatial norm of its time mean
is at most T^(-1) T^(1-1/p) times its cylinder norm. Therefore
norm_Lp(torus)(R(s,.)) ≤ T^(-1) T^(1-1/p) norm_Lp(Q)(f)
+ 2 T^(1-1/p) norm_Lp(Q)(g).
Taking the maximum graph norm proves the note's bound; spatial derivatives
are not used by this trace argument. R gives a continuous spatial-Lp curve
agreeing with f almost everywhere in time. Any two such curves agree throughout
[0,T], since a continuous nonzero difference would remain nonzero on a relative
neighborhood with positive time measure. This proves the characterization and
linearity as well as the bound, for both endpoint exponents.

## Note against Lean and separate definition assessments

All six names resolve in `lean/AnalysisBase/Spec/Sobolev/CylinderTrace.lean`.
Their existing namespaces are preserved; the module path is not a new namespace.
The argument `u.1 none` is the value, `u.1 (some none)` is the time derivative,
and `u.1 (some (some i))` is the i-th spatial derivative. The primitive has a
minus sign and upper endpoint T; the terminal mean subtracts P; the representative
adds P; and the initial slice is evaluated at exactly zero. The time mean uses
`T⁻¹`, not a normalized time measure. These details match both displayed formulas.

The following cells give separate assessments of each required aspect. “PASS”
for the representative column means independence of the stated spatial Lp class
on [0,T], not pointwise invariance of a raw function on spatial null sets.

| Definition | Body | Carrier/type | Independence of representatives | Characterizes the intended object | Arbitrary choice / default |
|---|---|---|---|---|---|
| `SpatialLp` | PASS: literally native `Lp ℝ p (torusMeasure d)` | PASS: real spatial Lp, correct probability measure | PASS: native a.e. quotient | PASS: exactly spatial Lp, not a bespoke surrogate | PASS: no selected trace or default value |
| `scalarTerminalPrimitive` | PASS: exactly minus the oriented interval integral from t to T | PASS: real scalar function of (t,x) | PASS on [0,T] as a.e. spatial classes; not a pointwise invariant on null spatial fibers | PASS: zero-terminal scalar primitive of g on integrable fibers; no claim it alone is f | PASS on the stated domain: junk integrals can affect only a spatial null set |
| `timeMean` | PASS: inverse length times integral over the open interval | PASS: spatial scalar function | PASS as a.e. spatial classes by Fubini and integral congruence | PASS: normalized time mean for T > 0 | PASS: no division by zero under the note's premise; integrals exist on a.e. fiber |
| `terminalTraceFun` | PASS: time mean of f-P | PASS: scalar terminal trace representative | PASS as a.e. spatial classes for representatives of the same value and derivative | PASS: equals R(T,.) and the unique continuous curve's terminal value | PASS: explicit formula, no arbitrary terminal datum or chosen witness |
| `canonicalRep` | PASS: terminal mean plus P | PASS: raw scalar function; its slices on [0,T] give spatial Lp classes | PASS for these slice classes; direct congruence theorem checked | PASS: agrees with f a.e. and yields the unique continuous time curve | PASS: formula determined by the two classes on [0,T]; no arbitrary continuous representative is chosen |
| `initialSlice` | PASS: `toLp` of R(0,.) when the guard holds | PASS: `SobolevGraph d T p → SpatialLp d p` | PASS: congruence of reconstructed slices followed by native Lp extensionality | PASS: proven equal to evaluation at zero of the unique continuous representative | PASS: zero fallback is excluded for every input in the stated domain, including p=infinity |

Supporting declarations inspected directly:

- `CylinderTraceTheorem.memLp_canonicalRep_initial_slice` requires only T ≥ 0,
  p ≥ 1 and the graph input, and applies `memLp_canonicalRep_slice` to the native
  Lp value and derivative. It does not assume its own conclusion.
- `initialTrace_apply_eq_initialSlice` unfolds the dependent if using that theorem,
  then uses `canonicalTimeRep_of_mem` at zero. Thus the guard does not weaken the
  definition to a zero map or assume a trace theorem as caller data.
- `canonicalRep_congr_ae_slice` takes only a.e. agreement of the two inputs and a
  slice time in [0,T]. Its proof swaps the product measure and uses equality of
  fiber integrals. This directly checks the note's claim for arbitrary representatives,
  beyond mere uniqueness for a fixed choice of Lp coercion.
- `HasWeakTimeDeriv.ae_eq_canonicalRep`, `isTimeRepresentative_sobolevTimeRep`,
  and `sobolevTimeRep_unique` identify the reconstructed curve with the input
  class and uniquely characterize it. `IsTimeRepresentative` unfolds to exactly
  continuity on [0,T] and almost-every-time, almost-every-space slice agreement.
- `continuousOn_canonicalTimeRep` handles p=1 separately using the integral of
  the spatial absolute value; its other branch includes p=infinity.
- `norm_sliceTrace_apply_le`, `norm_sliceTrace_le`, `norm_sliceTrace_sub_le`,
  and `sliceTrace_c1` have the premises and conclusions described under Behaviour.
  `sliceTrace` obtains its bounded-linear-map structure from proved additivity,
  homogeneity and the norm bound, rather than making them hidden input fields.

No challenge is assigned to this definition note; none was used as a replacement
for checking its actual body or the supporting characterization.

## Constants, endpoints, vacuity and junk-value checks

The explicit bound is uniform in u, dimension, the point s and all choices of
representatives. It depends only on T and p. Evans says only T, but the note
explicitly announces an explicit nonoptimal constant instead. This is compatible
with a uniform source-style estimate: for exponent a in [0,1], T^a ≤ max(1,T),
so the displayed constant is at most (T^(-1)+2) max(1,T), depending only on T.
The trace is a unique determined value, not an existential witness permitted
to depend on an unrelated test or on a terminal datum.

There are nonzero admissible inputs. For any real a,b, take f(t,x)=a+bt,
g(t,x)=b and every spatial derivative zero, for example T=1. These are in the
graph for every allowed p and any d. Direct integration gives
P(t,x)=b(t-T), tau(x)=a+bT, R(t,x)=a+bt and initial trace a. In particular
f=1, g=0 gives trace 1, excluding a vacuous or identically-zero interpretation.
These examples also test the signs and which endpoint is selected. The library's
`c1SobolevGraph` and `sliceTrace_c1` provide the corresponding general Lean
construction for globally C1 periodic functions; no new build was run here.

T > 0 ensures division by T is genuine. T=0 is outside the mathematical trace
claim; the totalized definition is still Lp-valued and its guard theorem even
covers that degenerate case. Negative T is also outside the claim. Both p=1 and
p=infinity are retained. At infinity `p.toReal = 0` and the real inverse of zero
is zero, deliberately implementing 1/infinity=0 as stated. At p=1 the increment
bound has exponent zero and is not falsely used as a continuity modulus.

On the closed time interval all scalar fiber integrals exist for almost every x,
because f and g are L1 on the product cylinder. The primitive is integrable on
the cylinder and f-P is integrable. The default zero of a nonintegrable Bochner
integral therefore cannot change any trace class. Single-fiber values on a spatial
null set can change; that is expected and correctly eliminated by Lp. Values of
raw `canonicalRep` outside [0,T] may depend on an extension of g and need not have
genuine integrals. The note gives a total formula on ℝ but claims trace/continuous
representative behavior only on [0,T]; its `sobolevTimeRep` is explicitly zero
outside that interval. No trace invariance outside the interval is inferred here.

Test derivatives use `fderiv` only on `C1PeriodicTest.toFun`, whose `contDiff`
field guarantees differentiability. Boundedness on the compact time-cell domain
and integrability of graph coordinates make the weak-pairing integrals genuine.
The graph does not impose a zero initial or terminal value on u: only the time
TESTS have zero faces. The C1 test family contains compactly supported interior
time tests and smooth periodic spatial tests, so neither empty tests nor the
restricted-measure compact-support trap erase the weak equation.

No weak compactness assertion for L1, no identification of the entire dual of
L-infinity with L1, and no unsupported general vector-valued integration principle
are used. The only scalar field is real; finite-p Banach completeness is available
from the native Lp type, and infinity is handled by scalar estimates. The graph's
option indexing is implementation detail with a clear standard mathematical
translation. This definition and its proved characterization provide the actual
initial trace; they are not a weak existence target replacing the desired object.

## Mechanical warnings and verification limitations

Attempted `python3 tools/mfg.py coherence` from this worktree. It exited before
computing or printing coherence warnings because `load_state` calls `memory_place`,
which was denied write access to
`~/WorkLocal/lean4mfg/memory.lock` by the sandbox. The lock was not
bypassed, and no export was loaded outside the required memory slot. Consequently
this comparison does NOT certify a clean mechanical coherence run.

Manual inspection of the six bodies and their graph/test definitions found no
project-defined nullary Prop used as an unproved theorem. In particular the guard
is a local proposition depending on u,d,T,p with a proved positive branch, not an
assumed fixed claim; the test predicates and weak equations all have their proper
parameters. A full exported-closure warning check remains unavailable for the
reason above. No audit, approval, review record, build, or git-writing command
was run. No other system's comparison or audit fixture was read. Only this
comparison file was changed in the worktree.

Form validation: the exact requested main-checkout `mfg.py audit-form` command
was run from this worktree on this comparison and returned exit status 0:
`the form is right (PASS)`.
