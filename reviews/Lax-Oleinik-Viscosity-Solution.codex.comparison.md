# Fidelity comparison — codex

## Source premises reconstructed before reading the note or Lean

The source consulted is the author's local LaTeX in
`literature/books/Tran2021/`, available in the main checkout's literature
collection. No other auditor's comparison was read.

`chapter-weakkam.tex:16-29` fixes a finite-dimensional flat unit torus,
an autonomous Hamiltonian H in C²(Tⁿ × Rⁿ), and a positive constant theta
such that theta I ≤ D²_pp H(x,p) ≤ theta⁻¹ I for every x,p. L is its
Legendre transform, not an independently chosen cost; L is C² and has
analogous uniform Hessian bounds after decreasing theta. Functions on the
torus are identified with their integer-periodic lifts. For every continuous
initial datum u₀, every x and every t ≥ 0, the value in
`chapter-weakkam.tex:145-168` is the infimum of the action plus u₀ at the
initial endpoint, over absolutely continuous curves ending at x. At t=0
it is u₀(x). Nonintegrable positive actions have infinite cost, not zero.

`chapter2-HJ.tex:653-658,745-756,816-824` states the Cauchy optimal-control
solution result: H is C², bounded uniformly continuous on bounded momentum
sets, convex in p and uniformly superlinear in p; the initial datum follows
the Cauchy problem's bounded uniformly continuous convention. The value
function solves u_t + H(x,Du)=0 for every positive time, with its initial
trace. Chapter 7 supplies the stronger periodic uniformly convex setting.
Viscosity tests quantify over all C¹ test functions at local contacts, with
≤0 at upper contacts and ≥0 at lower contacts. Continuity is part of the
solution notion; derivatives are of the tests, not of u.

`chapter1-HJ.tex:1664-1696,1788-1908` reconstructs the regularity and
uniqueness premises: u₀ is bounded C¹ with bounded gradient; H is uniformly
coercive and bounded uniformly continuous on each bounded momentum set.
The initial theorem also imposes global structural Lipschitz bounds on H;
the subsequent truncation remark removes them when comparing Lipschitz
solutions. There is a finite common space–time Lipschitz constant depending
on H and u₀ (and the dimension), uniform in x and all nonnegative times.
Every competing Lipschitz viscosity solution with the same initial data
coincides with this solution at every nonnegative time. No assumption that
the desired value function already solves the PDE belongs among these
premises. Bounds and witnesses may depend on H, u₀ and dimension, not on
the evaluation points or times.

Theorem 1.38 and its following sentence (`chapter1-HJ.tex:1911-1919`)
explicitly relax the initial datum to BUC ∩ Lip; this was also checked
before opening the notes or Lean.

This source reconstruction was written before opening either requested
note, either target's Lean module, or either challenge.

## Source against note; note against Lean

The bibliography key `tranHamiltonJacobiEquationsTheory2021` exists in
`bibliography/mfgv10_nn.bib:16365`. Theorem 2.25 is exactly the value-function
viscosity assertion in `literature/books/Tran2021/chapter2-HJ.tex:816-824`.
Definition 7.3 and its preceding Cauchy formula occur at the cited
`literature/books/Tran2021/chapter-weakkam.tex:145-168`. The source's
continuous torus datum is precisely continuous periodic u₀ in Euclidean
coordinates. The note explicitly specializes the general Cauchy theorem
to the chapter's periodic uniformly convex setting. The switch from H
to its dual L is mathematically equivalent under these bounds, as checked
below; it does not hide an extra restriction or assume the desired PDE.

`lean/PDEBase/Control/LaxOleinikViscosity.lean:108` and
`Challenges/PDEBase/Control/LaxOleinikViscosity.lean:33` state the same
four conclusions as the note: the two viscosity inequalities on Ioi 0,
the exact initial value, continuity on every closed finite strip, and
boundedness of the image of each such strip. The function's arguments
are (t,x), correctly mapped from the note's notation u(x,t). The covector
is converted to the Euclidean gradient by the inverse Riesz map, with no
sign or dual-order reversal. In particular the equation is u_t+H(x,Du)=0.

Continuity missing from the bare PDE predicate is genuinely supplied by
the third conjunct. Positive-time points are interior to some strip, so
this supplies ambient continuity there; at zero it supplies the correct
one-sided continuity. The initial identity alone would not suffice, but
both are proved here. The note's wording that the book gives no initial
regularity is imprecise: continuity accompanies its solution notion. The
formal conjunction has exactly the required content. For T<0 the strip
is empty, and for T=0 it is the initial time slice; these harmless extra
quantifiers do not evade any positive-time assertion.

The boundedness radius may depend on L,θ,n,u₀,T, never on x or t within
that strip. No uniform-in-T boundedness is claimed (and L=‖v‖²/2+c
shows why it would be false). There is no arbitrary solution witness:
the asserted solution is the specified action infimum. The theorem
establishes the actual PDE with its trace and regularity, not just an
algebraic property of the semigroup.

Independent mathematical check: boundedness follows from the constant
path and the uniform lower bound for L. Dynamic programming plus short
straight paths yields the upper test inequality by testing every velocity;
near-minimizing paths yield the lower test inequality using coercivity to
control their motion. Legendre duality turns those inequalities into the
stated Hamiltonian inequalities. The modulus of continuity of the periodic
initial data, the short-time displacement estimate and the constant path
give uniform convergence to u₀ as t decreases to zero. Dynamic programming
and periodic compactness give continuity for positive times. Thus the
regularity conjuncts match the source notion and are not independent
premises smuggled into a bundle.

## Binder and hypothesis inventory

Here E = EuclideanSpace ℝ (Fin n). Repeated binders retain the classification
shown below at every occurrence. The table expands all five fields of the
only project structure in the target assumptions, and the predicates in the
statement's definitional closure. Conditions on competitors and test functions
are local to their quantifiers, not extra assumptions on the theorem.

| Binder or hypothesis | Classification | Meaning / evidence |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension of the flat torus. The harmless n=0 case is discussed below. |
| θ : ℝ | standing | Uniform Tonelli parameter, chapter 7 introduction and Appendix D. |
| L : E → E → ℝ | standing | Periodic Lagrangian, the dual formulation of the chapter's Hamiltonian. |
| hL : IsPeriodicTonelli L θ | standing | Exactly the five fields expanded next. |
| hL.theta_pos : 0 < θ | standing | Source's positive uniform convexity constant. |
| hL.periodic : ∀ v, IsPeriodic (L · v) | standing | L is defined on Tⁿ in its first variable. |
| hL.periodic's v : E | standing | Periodicity holds for every velocity. |
| hL.contDiff : ContDiff ℝ 2 (uncurry L) | standing | Joint C² regularity, not merely separate differentiability. |
| hL.hess_lower : ∀ y v w, θ * ‖w‖² ≤ D²_vv L(y,v)[w,w] | standing | Lower matrix inequality in quadratic-form notation. |
| hL.hess_lower's y : E | standing | Every position. |
| hL.hess_lower's v : E | standing | Every velocity. |
| hL.hess_lower's w : E | standing | Every direction in the matrix inequality. |
| hL.hess_upper : ∀ y v w, D²_vv L(y,v)[w,w] ≤ θ⁻¹ * ‖w‖² | standing | Upper matrix inequality. |
| hL.hess_upper's y : E | standing | Every position. |
| hL.hess_upper's v : E | standing | Every velocity. |
| hL.hess_upper's w : E | standing | Every direction. |
| u₀ : E → ℝ | source | Initial datum in Definition 7.3. |
| hu₀_per : IsPeriodic u₀ | standing | Initial datum is a function on the torus. |
| IsPeriodic's k : Fin n → ℤ | standing | Every integer translation, for both u₀ and L. |
| IsPeriodic's x : E and translation equality | standing | Equality at every lift of a torus point. |
| hu₀_cont : Continuous u₀ | source | Continuous torus datum in Definition 7.3. |
| Solution conclusion's time domain Ioi 0 | source | PDE on every strictly positive time. |
| Initial-value conclusion's x : E | source | Initial trace at every spatial point. |
| Continuity conclusion's T : ℝ | source | Every finite strip; negative T gives the empty strip. |
| Continuity's p : ℝ × E and membership in Icc 0 T ×ˢ univ | typing | A point of the closed strip where continuity is asserted. |
| Boundedness conclusion's T : ℝ | source | Every finite strip, with a bound allowed to depend on T. |
| Image-map p : ℝ × E and membership in Icc 0 T ×ˢ univ | typing | Values on the strip, not boundedness of the spatial domain itself. |
| Boundedness's implicit radius M | source | Existential real bound for solution values on that strip. |
| hamOfTonelli/velOfMom's y : E | source | Position in the Legendre transform. |
| hamOfTonelli/velOfMom's p : E | source | Momentum in the Legendre transform. |
| velOfMom's existential v : E, DvL L y v = p | typing | Implements the unique inverse of DvL; existence and uniqueness follow from hL, not assumed independently. |
| DvL's x : E, v : E | source | Position and velocity where the velocity gradient is taken. |
| cauchyValue's r : ℝ and equality r = cauchyAction ... | typing | Set comprehension for the real-valued cost infimum. |
| cauchyValue's ω : ℝ → E | source | Velocity of an absolutely continuous competitor ending at x. |
| CauchyAdmissible's IntervalIntegrable ω volume 0 t | source | Absolutely continuous paths represented by their integrable velocities. |
| CauchyAdmissible's IntervalIntegrable (L(path ...,ω)) volume 0 t | standing | Only finite-action competitors; infinite costs cannot lower this finite infimum. |
| path's x : E, t : ℝ | source | Prescribed terminal point and time. |
| path's s : ℝ | source | Evaluation time along the competitor; only the action interval is used. |
| path/action's integration variable σ or r : ℝ | typing | Dummy variable of Lebesgue integration. |
| Viscosity predicate's I : Set ℝ | typing | Instantiated with the stated open time interval. |
| Viscosity predicate's H and u | typing | Instantiated Hamiltonian and candidate, not arbitrary extra data. |
| Hamiltonian lambda's time argument | typing | Ignored because the source H is autonomous. |
| Hamiltonian lambda's x : E, D : E →L[ℝ] ℝ | typing | Position and spatial covector; Riesz gives the source's Euclidean gradient. |
| Solution's subsolution component | source | Upper test inequality for the Cauchy equation. |
| Solution's supersolution component | source | Lower test inequality for the same equation. |
| Subsolution's φ : ℝ × E → ℝ | source | Arbitrary C¹ upper test function. |
| Subsolution's ContDiff ℝ 1 φ | source | The differentiability requirement on that test. |
| Subsolution's t₀ : ℝ and t₀ ∈ I | source | Every interior time. |
| Subsolution's x₀ : E | source | Every spatial point. |
| Subsolution's IsLocalMaxOn (u − φ) (I ×ˢ univ) (t₀,x₀) | source | Local upper contact; equivalent to the source's strict normalized test. |
| Supersolution's φ : ℝ × E → ℝ | source | Arbitrary C¹ lower test function. |
| Supersolution's ContDiff ℝ 1 φ | source | Differentiability of the lower test. |
| Supersolution's t₀ : ℝ and t₀ ∈ I | source | Every interior time. |
| Supersolution's x₀ : E | source | Every spatial point. |
| Supersolution's IsLocalMinOn (u − φ) (I ×ˢ univ) (t₀,x₀) | source | Local lower contact. |

## Definition checks, vacuity and junk values

These are judgments on the definitions as used under the audited hypotheses;
they do not assert that their unrestricted totalized versions are sound
mathematical definitions for arbitrary L or negative horizons.

| Definition | Body | Carrier/type | Independence of representatives | Characterizes the intended object | Arbitrary choices / junk |
|---|---|---|---|---|---|
| Euc and IsPeriodic | PASS: Euclidean space and every integer translation | PASS: finite-dimensional real Hilbert space | PASS: invariance is exactly descent to the unit torus | PASS: no restriction to a single period direction | PASS: no choice |
| IsPeriodicTonelli and DvL | PASS: joint C² and both Hessian inequalities | PASS: real scalar L, Euclidean gradients | PASS: differentiation of periodic lifts is translation invariant | PASS: the Appendix D hypothesis | PASS: C² makes both fderiv levels genuine, and θ>0 excludes inverse-of-zero |
| velOfMom and hamOfTonelli | PASS: solve DvL=p and take p·v−L | PASS: finite real Hamiltonian | PASS: the inverse is unique and periodic in position | PASS: equals the actual finite Legendre supremum | PASS: Classical.choose selects a unique velocity; the fallback 0 is unreachable |
| path, CauchyAdmissible, cauchyAction | PASS: terminally anchored integral and forward action | PASS: AC curves represented by L¹ velocities with finite action | PASS: changing velocity a.e. changes neither path on the interval nor action | PASS: every AC finite-action curve ending at x has this representation | PASS: both integrability requirements are present |
| cauchyValue and laxOleinikSemigroup | PASS: infimum of those costs | PASS: finite real value for t≥0 | PASS: translating a lift and path by the same integer preserves cost | PASS: all torus homotopy classes are included by fixing the final lift and leaving the initial point free | PASS: nonempty and bounded below, so real sInf is genuine |
| IsViscositySolution and its two components | PASS: both signed test inequalities | PASS here: continuity is supplied separately | PASS: only values on the open time domain enter | PASS here: PDE predicate plus supplied continuity and trace is the source solution notion | PASS: derivatives of C¹ tests, no derivative of nonsmooth u |

For the Legendre choice check, strong convexity makes
v ↦ L(y,v)−p·v coercive and strictly convex. Its unique minimizer solves
DvL(y,v)=p. This proves that the conditional fallback in
`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:107` is never selected.
The supporting-plane inequality shows this v maximizes p·v−L(y,v).
The implementation supplies the same checks in
`lean/PDEBase/Control/MinimizerRegularity.lean:159` and
`lean/PDEBase/Control/MinimizerRegularity.lean:234`, including boundedness
of the supremum. The inverse function theorem makes v(y,p) C¹; H is C²
and D²_pp H=(D²_vv L)⁻¹, with the same two-sided bounds. Thus choosing L
as the primitive datum does not enlarge the source's class improperly.
This is a mathematical verification of the equivalence, not an assumption
of the unproved converse bridge mentioned in the note.

Compactness of one periodic cell bounds L(y,0), DvL(y,0) and u₀.
Taylor's theorem and θ>0 give L(y,v) ≥ a‖v‖²−b for a>0. Hence every
admissible action is bounded below by −bt−‖u₀‖∞. The zero velocity is
admissible and has finite action tL(x,0)+u₀(x). These prove the two
conditions required to use real sInf; neither an empty nor an unbounded
cost set can produce a default zero. A nonintegrable AC action has value
+∞ in the source (L is bounded below) and cannot affect this finite
infimum. Integrable velocities reconstruct AC paths by the fundamental
theorem of calculus. At t=0 all actions equal u₀(x), so the initial trace
is genuine. Arbitrary definitions outside t≥0 have no effect here.

A torus AC curve lifts to an AC Euclidean curve; choosing its final lift
as x includes every winding class. Two lifts differ by an integer constant,
which leaves both L and u₀ invariant. No representative is privileged.
The supremum of test slopes or a classical derivative of u is never used
to define viscosity solution. Global C¹ tests suffice: extend a local test
using a smooth cutoff near its contact point. Add a constant to normalize
contact and a small positive/negative squared distance to make it strict,
without changing its first derivative. On the open time intervals relative
and ambient extrema coincide. This also agrees with Tran's exercises after
Definition 1.5 (`chapter1-HJ.tex:375-386`).

Nonvacuity witness: in every positive dimension take L(x,v)=‖v‖²/2,
θ=1 and u₀=0. All five Tonelli fields hold, H(x,p)=‖p‖²/2, and u=0;
the constant path gives the minimum zero. For a check against accidental
zero semantics, take instead L(x,v)=‖v‖²/2+c and u₀=a: the true value is
a+ct, H=‖p‖²/2−c, and u_t+H(x,0)=0 with the correct sign. Dimension zero
reduces to precisely this scalar ODE, so admitting n=0 introduces no
false or missing endpoint. These are explicit mathematical witnesses,
not newly compiled Lean witnesses.

## Mechanical checks and scope

`mfg.py coherence` completed with `coherence: 1598 notes, 0 problems`.
It printed one aggregate informational message that 371 upstream declarations
lack notes; it printed no warning for these statements, and no zero-argument
Prop warning. Inspection of the expanded closure also finds no hidden fixed
proposition assumed as a theorem. The imported project predicates in these
targets have explicit mathematical arguments.

All hypotheses translate directly into ordinary finite-dimensional PDE
language. No compact-support density claim, L∞ dual identification, vector
integration without a complete target, or weak compactness inference from
L¹ boundedness occurs. The vector space is an explicit finite-dimensional
real Hilbert space. No boundary or exponent endpoint is suppressed.
The mathematical comparison is a source/statement audit; no fresh Lean
build, kernel replay, audit record or approval was performed.

## Source slips and verdict

The note's blanket sentence that no listed misprint concerns the statement
is too broad for its dependencies. The already recorded row 33 in
`paper_registry/misprints/Tran2021.md` matters to the action formula:
an a.e. integrable derivative alone does not imply absolute continuity
(the Cantor function is a counterexample). The source's following sentence
explicitly chooses AC paths, and these definitions correctly encode that
reading. Row 1 corrects Du to the test gradient in Definition 1.5; Lean
correctly differentiates the test. Row 26 corrects the upper barrier in
the regularity proof to u₀+C₀t; no audited conclusion uses the misprinted
minus sign. These are already logged source slips, not new faults in
either target. The note states the AC reading and links the viscosity
notion; improving its misprint cross-reference would make it clearer.

Verdict: PASS — The stated mathematical scope, quantifiers and conclusions
match the source in the explicitly disclosed periodic setting. Every
substantive assumption is accounted for; finite infima, integrable actions,
unique Legendre inversion and genuine test derivatives exclude the relevant
vacuity and junk-value traps. No counterexample to the audited statement
was found. This verdict concerns fidelity, not a new proof-check record.

Validation: `mfg.py audit-form` passed for this completed comparison.
A whitespace-normalized textual comparison also confirmed that every
audited production signature equals its corresponding challenge signature.
Only the two requested comparison files were written by this audit.
