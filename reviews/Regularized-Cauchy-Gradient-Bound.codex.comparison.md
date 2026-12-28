# Independent fidelity comparison (codex)

## Source premises recorded before inspecting Lean

I read `literature/books/Tran2021/chapter-weakkam.tex` before opening the target
notes in full, their Lean, or their challenges. The bibliography key
`tranHamiltonJacobiEquationsTheory2021` identifies Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, GSM 213 (2021). Chapter 7, lines 17–29,
assumes a positive finite dimension, the unit flat torus, a periodic C²
Hamiltonian, and one positive constant θ bounding its momentum Hessian
between θI and θ⁻¹I at every position and momentum. Its Legendre dual L has
the corresponding C² and two-sided velocity Hessian bounds. All spatial
functions below are functions on this torus (equivalently periodic lifts).
The critical constant is H̄(0), and cell solutions are viscosity solutions
unless sufficient classical regularity is asserted.

Source: Lemma 7.25, lines 1216–1258; setup 1157–1201. Fix the normalized
Hamiltonian, a Lipschitz critical solution u and a standard mollifier ρ.
For every ε>0 take the classical solution with initial datum ρ_(ε⁴)*u.
There is a positive C independent of ε such that ε‖wt‖∞+‖Dw‖∞≤C on
the closed unit time slab. C may depend on H,n,u and the fixed mollifier.
The printed proof's Bernstein argument explicitly treats small ε. The
standard mollifier convention is in `appendix-HJ-notions.tex:146–149`: C∞,
nonnegative, compact support contained in the open unit ball, integral one.

Source-stage observation: Chapter 1, `chapter1-HJ.tex:1289–1296`,
explicitly assumes uniform coercivity of ½H²+DxH·p. Chapter 7 does not.
The recorded correction in `docs/SPEC_CHANGES.md`, 15 December 2026,
adds this premise to these eight statements. Its classification must be
`ruled`, not an unprinted Chapter 7 standing assumption.

## Binder and hypothesis table

Rows for a predicate expand every mathematical clause and every project
structure field; they apply at each occurrence of that predicate in this
statement. Bound variables in definitions and conclusion witnesses are
listed too, without treating conclusions as assumptions.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, including n = 0 | ruled (plan.md section 14, explicit finite-dimensional setting; zero-dimensional proof below) |
| θ : ℝ | standing |
| L : ℝⁿ → ℝⁿ → ℝ | standing |
| hL : IsPeriodicTonelli L θ | standing |
| hL.theta_pos : 0 < θ | standing |
| hL.periodic : for every velocity v, L(·,v) is integer-periodic | standing |
| hL.contDiff : jointly C² L | standing |
| hL.hess_lower : for all y,v,w, θ‖w‖² ≤ D²vvL(y,v)[w,w] | standing |
| hL.hess_upper : for all y,v,w, D²vvL(y,v)[w,w] ≤ θ⁻¹‖w‖² | standing |
| hΦ : IsCoercivePhi (hamOfTonelli L) | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.N : every real lower threshold | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.R : an existential radius, with 0 ≤ R | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.x : every position, independently of R | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.p : every momentum with R ≤ ‖p‖, requiring N ≤ Φ(x,p) | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| c : ℝ, the cell level | ruled (plan.md section 14; removal-of-normalization proof below) |
| u : ℝⁿ → ℝ | source |
| hu_cont : Continuous u | source |
| hu_per : IsPeriodic u | standing |
| hu : IsCellSolution H 0 c u | source |
| Existential C : ℝ before ε,w,x,t | source |
| Every ε : ℝ | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026, decision 8) |
| ε∈(0,1) | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026, decision 8) |
| Every w : ℝⁿ×ℝ → ℝ | source |
| IsRegularizedCauchySolution H ε (mollify ρ (ε⁴) u) w | source |
| Every spatial point x | source |
| Every t∈(0,1], left derivative at 1 | source |
| IsCellSolution.subsolution: every x and every p in the Fréchet superdifferential, H(x,p) ≤ c | source |
| IsCellSolution.supersolution: every x and every p in the Fréchet subdifferential, c ≤ H(x,p) | source |
| Each Fréchet differential: every η > 0, the defining affine error inequality eventually as y → x | standing |
| ρ : ℝⁿ → ℝ | source |
| hρ : IsStandardMollifier ρ | source |
| hρ: ContDiff ℝ ∞ ρ | standing |
| hρ: every x, 0 ≤ ρ(x) | standing |
| hρ: tsupport ρ contained in the OPEN unit ball | standing |
| hρ: integral of ρ equals 1 | standing |
| IsRegularizedCauchySolution: IsViscousHJSolutionL(ε³,0,ε⁻¹H,1,w) | source |
| IsViscousHJSolutionL.x_smooth: each t∈(0,1], C² spatial slice | source |
| IsViscousHJSolutionL.t_smooth: each x, C¹ within (0,1] in time | source |
| IsViscousHJSolutionL.cont: continuity on ℝⁿ×[0,1] | source |
| IsViscousHJSolutionL.bdd: some C bounds w on the slab | standing |
| IsViscousHJSolutionL.grad_bdd: some G bounds Dw on ℝⁿ×(0,1] | source |
| IsViscousHJSolutionL.eq: every (x,t) with t∈(0,1], wt−ε³Δw+ε⁻¹H(x,Dw)=0 | source |
| IsRegularizedCauchySolution: every t∈[0,1], integer-periodic spatial slice | standing |
| IsRegularizedCauchySolution: every x, w(x,0)=g(x) | source |
| IsPeriodic: every lattice vector k : Fin n → ℤ | standing |
| IsPeriodic: every x, f(x+k)=f(x) | standing |

## Definitions, assumptions and warning checks

The actual declarations are open challenge targets, with `sorry` proofs, not
implemented theorems in `lean/`. This is a statement audit, not a kernel
verification or a proof-status approval. I read no other system's comparison.

`IsPeriodicTonelli` in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`
has exactly the five fields listed above. There is no unnamed extra growth
condition or bundled existence theorem. Its lower Hessian bound makes
v ↦ L(x,v)−p·v strongly convex and coercive, so it has a unique minimizer
with DvL=p. Consequently `velOfMom`'s zero fallback is unreachable and its
`Classical.choose` is unique. The inverse function theorem gives a C¹ inverse
velocity map; differentiating p·v−L gives Hp=v and Hx=−Lx, hence H is C².
The inverse velocity Hessian has the same two-sided θ bounds. This proves
that starting with L rather than H preserves the book's class, and that the
Fréchet derivative in `hjPhi` is genuine. See also the explicit derivative
proof in `lean/PDEBase/Control/MinimizerRegularity.lean:371`.

`hjPhi` and `IsCoercivePhi` in
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:62` evaluate the joint derivative
in direction (p,0), exactly DxH·p. The radius is chosen before x,p. This is
uniform coercivity, not pointwise coercivity or an infimum with a junk value.
The new premise is an expressly authorized correction, not a claim that
Chapter 7 prints it.

For these definitions, the body and carrier agree with their mathematical
meaning under the stated hypotheses; the derivative and Legendre choices
are well defined. Integer periodicity makes the lifted functions independent
of the representative of the torus point. The unit cell is (0,1]ⁿ, has volume
one, and represents the unit flat torus; its half-open boundary convention
does not impose a PDE boundary condition.

I ran `mfg.py coherence` without `--write`. It reported an out-of-date
`docs/ledger.csv` and a global informational count of 368 upstream
declarations without notes. It printed no argument-free-Prop warning for
any of these eight declarations. The export is stale: each note's generated
Lean listing omits hΦ, whereas its handwritten Statement and the current
challenge include it. My verdict is on that current challenge and handwritten
mathematical statement; the generated listing is not an accurate rendering
of this version and must be regenerated by the record workflow. I did not
change it. I also inspected the relevant definitions as text: the predicates
have mathematical arguments, not hidden fixed claims disguised as hypotheses.

The setting is explicit finite-dimensional real Euclidean calculus and the
unit periodic cell, as `plan.md` section 14 requests. All the hypotheses can
be stated in ordinary mathematical language. No Banach target assumptions
are silently missing; no identification of (L∞)* with L¹ is used. No L¹
weak sequential compactness is presumed.

`IsCellSolution` is the conjunction of viscosity sub- and supersolution
tests, not an equality using `fderiv u` where u may be nonsmooth. The domain
is all of ℝⁿ, so relative and ordinary Fréchet differentials agree. Continuity
and periodicity are supplied separately wherever used. Quadratic coercivity
of H bounds admissible upper-test slopes, giving the usual Lipschitz bound
for continuous periodic subsolutions. Thus replacing the book's Lipschitz
cell solutions by continuous periodic cell solutions loses no condition.
These definitions' bodies, carriers, representative independence and
characterization all pass; they contain no arbitrary choice.

`IsRegularizedCauchySolution` is expanded in the table, including every
field of `IsViscousHJSolutionL` in
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132`. The bounds in that class
are qualitative and may depend on ε and the solution; they do not assume
the desired uniform-in-ε estimate. For positive ε, multiplying the equation
by ε gives exactly εwt+H=ε⁴Δw. The derivative at t=1 is the left derivative
within (0,1]; this interval has unique derivatives there. Spatial C² and
time C¹ regularity exclude derivative fallbacks. No values at times outside
[0,1] are asserted or used. The class does not require the `IsHeatRegular`
bundle or joint continuity of all derivatives: those are not hidden premises.
Its stated classical derivatives and bounded gradient suffice for comparison;
interior parabolic regularization supplies stronger regularity when needed.
The body, carrier, restricted-time characterization and absence of choices
are appropriate for the stated classical problem.

The mollifier body has the actual support inclusion `tsupport ρ ⊆ ball 0 1`,
not merely `HasCompactSupport` relative to a restricted measure. In finite
dimension this closed support is compact. Continuity and support make its
integral genuine. With δ=ε⁴>0, the inverse powers in `mollify` are nonzero
and the change of variables y=δz gives the normalized convolution of the
source. A continuous periodic u is bounded, so the product defining the
convolution is integrable. The body, scalar carrier, normalization and
characterization pass, with no representative or choice dependence.

## Source → note → current Lean

Current target: `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:145`.
The handwritten note and Lean agree on ε|wt|+‖Dw‖≤C for all spatial
points and t∈(0,1], with C selected before ε and w. The norm of Dw is
the Euclidean norm. The sum is pointwise rather than the sum of two
separate suprema; these formulations are equivalent up to replacing C
by 2C, without changing its permitted dependencies.

The restriction to ε∈(0,1) is explicitly stated and authorized by owner
decision 8 in `docs/proposals/TRAN-CH7-STATEMENTS.md:890`. It is not a
claim to cover the printed “every ε>0” range. At t=0, the solution class
need not define a time derivative; the initial spatial derivative is
that of the smooth mollification and is bounded by Lip(u). The value at
a single time does not affect the source's essential-supremum bound.
At t=1 the left derivative is included, not a derivative of an arbitrary
extension. The note explains both endpoint conventions. hΦ is the
recorded 15 December correction.

The level c need not be zero. This modest generalization can be checked
directly, without assuming that hΦ is unchanged by subtracting a constant
from H. Let gε=ρ_(ε⁴)*u. Its gradient is uniformly bounded and
ε⁴‖D²gε‖ is bounded. Barriers gε±At/ε therefore bound time increments;
comparison with time translates gives |εwt|≤A. At an interior maximum
of ‖Dw‖²/2, the Bernstein inequality gives
DxH·Dw+ε⁴‖D²w‖²≤0. For sufficiently small ε (depending on n), the
trace inequality and the PDE yield Φ(x,Dw)≤constant, so hΦ bounds
Dw. The initial maximum is handled by the bound on Dgε. The remaining
compact ε range below 1 is uniformly parabolic, with uniformly smooth
mollified initial data, so the usual fixed-viscosity estimates extend
the bound to the entire stated interval. None of these steps requires
c=0. This is the proof sketch for the section 14 generalization.

## Constants and nonvacuity

C may depend on L,θ,n,u,c,ρ and the coercivity modulus. It must not
depend on ε,w,x,t. The existential qualitative G in each solution's
definition can depend on ε,w, so it cannot itself prove the target.
The unquantified sign of C is harmless: any witness can be enlarged to
max(C,1). A continuous periodic cell solution is Lipschitz by coercivity,
so the mollifier bounds are consequences, not missing hypotheses.

For L=‖v‖²/2, θ=1, c=0, u=0, a normalized smooth bump supported in
the ball of radius 1/2 is a valid ρ and w=0 solves every problem. The
new coercivity hypothesis holds. For n=0 the unit space has one point
and its volume is one; ρ=1 is a standard mollifier. With L=ℓ and
c=−ℓ, w(t)=u−ct/ε and the left side is |c|, uniformly in ε.
This verifies the zero-dimensional case.

The definition and junk-value checks above ensure genuine derivatives
and convolution. The mollifier support is checked in the ambient
Euclidean space. There is no L¹ compactness assertion or scalar duality
identification. This is the substantive uniform gradient/time-derivative
bound, with no uniform estimate assumed in a bundle.

Verdict: PASS
The current statement matches the disclosed, ruled small-viscosity version
of Lemma 7.25 and its justified removal of the critical-level normalization.
