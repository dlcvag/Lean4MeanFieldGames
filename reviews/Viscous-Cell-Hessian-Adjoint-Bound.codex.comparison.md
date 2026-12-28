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

Source: Lemma 7.24, lines 1117–1140, with the construction at 1037–1055.
For the classical cell solutions uε and their nonnegative normalized
stationary adjoints σε, there is a positive C, independent of ε∈(0,1),
such that ∫|D²uε|²σε≤C. The adjoint solves
−div(DpH(x,Duε)σε)−εΔσε=0 and has total mass one. C depends on H,n and
the uniform gradient bound derived previously, not on ε, uε's additive
constant, or a particular choice of solution.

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
| Existential C : ℝ, preceding all viscous parameters | source |
| Every ε : ℝ | source |
| Every c : ℝ | source |
| Every u : ℝⁿ → ℝ | source |
| Every σ : ℝⁿ → ℝ | source |
| ε ∈ Ioo 0 1 | source |
| IsViscousCellSolution H ε c u | source |
| IsStationaryAdjointDensity H ε u σ | source |
| Coordinate indices i : Fin n | typing |
| Coordinate indices j : Fin n | typing |
| Integration variable x in the unit cell | standing |
| IsViscousCellSolution: ContDiff ℝ 2 u | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026, decision 7) |
| IsViscousCellSolution: IsPeriodic u | standing |
| IsViscousCellSolution: every x, H(x,Du)=εΔu+c | source |
| IsStationaryAdjointDensity: Continuous σ | source |
| IsStationaryAdjointDensity: IsPeriodic σ | standing |
| IsStationaryAdjointDensity: every x, 0 ≤ σ(x) | source |
| IsStationaryAdjointDensity: integral of σ on the unit cell equals 1 | source |
| IsStationaryAdjointDensity: every test φ : ℝⁿ → ℝ | source |
| Adjoint test: ContDiff ℝ 2 φ | source |
| Adjoint test: IsPeriodic φ | standing |
| Adjoint weak identity: integral of (DpH·Dφ−εΔφ)σ equals 0 | source |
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

## Source → note → current Lean

Current target: `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:105`.
The note and Lean both put C before ε,c,u,σ and retain the whole interval
0<ε<1. The coordinate double sum is the squared Frobenius norm of D²u,
not the operator norm and not the square of the trace. The probability
normalization of σ is required; without it arbitrary rescaling would
destroy the estimate. The weak adjoint uses the correct signs:
its test operator is DpH·Dφ−εΔφ.

The C² solution reading is the recorded decision 7; hΦ is the recorded
15 December correction. Both differences are plainly disclosed in the
Statement and Fidelity section. The book's twice-differentiated equation
uses more regularity than it states, as the already logged finding
`TRAN-LEM-7-24-REGULARITY` explains. That proof gap is not repaired by
assuming C⁴ in the Lean statement.

An independent mathematical route is to take second spatial differences
of the equation, or regularize and pass to the weak differentiated
equation. With the uniform gradient bound, Hxx and Hxp are bounded on
the relevant compact momentum set. Uniform convexity and Young's
inequality give, after summing directions, a lower bound by a positive
multiple of ‖D²u‖² minus a uniform constant. Pairing with the stationary
adjoint annihilates its linearized operator, leaving the desired estimate.
The approximation needs only the C² coefficients on this compact set;
one must justify it rather than use an undefined fourth derivative.
For ε bounded away from zero, the corresponding uniformly elliptic
estimates are uniform on the compact viscosity range. Thus the target
keeps a plausible full estimate, not an identity already hidden in hσ.

## Constants, vacuity and junk values

C may depend on L,θ,n and the coercivity modulus, but not on ε,c,u,σ.
The equation forces c to be the unique viscous critical constant, and
the solution is unique up to addition; the Hessian is unaffected by
that addition. The normalized stationary density is unique. Quantifying
over all admissible solutions therefore does not enlarge the source's
estimate improperly. Although the conclusion does not demand C>0,
replacing any witness by max(C,1) recovers the positive constant of the
source with the same parameter dependence.

C² u makes D²u continuous and periodic. Continuous periodic σ is
bounded; hence the integrand is continuous and bounded on the closure
of the unit cell, so it is integrable. Its integral cannot be the default
zero of a divergent Bochner integral. C² test functions and smooth H
also make every stationary weak integral genuine.

For L=‖v‖²/2, θ=1, u=0, c=0, σ=1 and every positive ε, all hypotheses
hold and the Hessian integral is zero. This is an explicit mathematical
witness, not a claim that an existence target has been proved in Lean.
For n=0 all Hessian sums are empty and the integral is zero; C=0 works.
This checks the extra dimension admitted by the type. No compact-support
or scalar-duality trap enters. This is the actual weighted Hessian bound,
not a weaker energy estimate with ε multiplying its left side.

Verdict: PASS
The estimate, uniformity and definitions match Lemma 7.24 with the
recorded coercivity and C² rulings. Its documented source regularity gap
remains a proof obligation, not an extra hypothesis.
