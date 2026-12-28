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

Source: Remark 7.27, lines 1329–1333; setup at 1157–1201. The section
normalizes H̄(0)=0, fixes a Lipschitz cell solution u, chooses a nonnegative
smooth compactly supported standard mollifier of mass one, and for each
ε>0 uses initial datum u^(ε⁴). The equation εwt+H(x,Dw)=ε⁴Δw on the
unit time interval has a unique smooth solution wε. The remark asserts
existence without proving it. The solution depends on H, ε and the initial
datum. Any extension to arbitrary smooth periodic initial data is an
auxiliary mathematical claim, not literally the remark.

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
| ε : ℝ | source |
| hε : 0 < ε | source |
| g : ℝⁿ → ℝ, arbitrary initial datum | ruled (plan.md section 7, project-lemma ruling of 22 November 2026) |
| hg_lip : there exists K : NNReal with LipschitzWith K g | ruled (plan.md section 7, project-lemma ruling of 22 November 2026) |
| hg_per : IsPeriodic g | standing |
| Existential w : ℝⁿ×ℝ → ℝ | ruled (plan.md section 7, project-lemma ruling of 22 November 2026) |
| Witness IsRegularizedCauchySolution H ε g w | ruled (plan.md section 7, project-lemma ruling of 22 November 2026) |
| Every competing w′ : ℝⁿ×ℝ → ℝ | ruled (plan.md section 7, project-lemma ruling of 22 November 2026) |
| Competing IsRegularizedCauchySolution H ε g w′ | ruled (plan.md section 7, project-lemma ruling of 22 November 2026) |
| Every spatial point x in the uniqueness conclusion | source |
| Every t∈[0,1] in the uniqueness conclusion | source |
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

## Source → note → current Lean

Current target: `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:125`.
The note is tagged `project-lemma` and discloses that the source remark
only asserts the problems needed there, while this target allows any
Lipschitz periodic datum g. The theorem is therefore judged as the stated
auxiliary extension under the project-lemma ruling, not as a verbatim
copy of Remark 7.27. No critical-level normalization or cell-solution
premise is needed for this initial-value existence theorem.

The conclusion is ∃w followed by uniqueness on ℝⁿ×[0,1]. It is deliberately
not ∃!w as functions on all ℝⁿ×ℝ, which would be false because values
outside the time slab are unrestricted. The note and Lean agree about
this limitation and the positive-time classical regularity. The source's
word “smooth” is read in this finite regularity class; no infinite
regularity is claimed from C² H.

## Independent proof sketch of the project lemma

Divide by ε>0 to obtain viscosity ν=ε³ and Hamiltonian F=ε⁻¹H. For
fixed ε the local mild heat-semigroup construction from Lipschitz g
works in the space of bounded functions with bounded spatial gradient: F
is locally Lipschitz in momentum uniformly in x. It is uniformly so on
each bounded gradient range by periodicity. At positive time the solution
regularizes to the classical class.

Global continuation on the finite slab uses a priori bounds. Constant
barriers min(g)−Mt and max(g)+Mt, with M≥supₓ|F(x,0)|, bound w. For
Lipschitz initial data use the local bounded-gradient solution first, then
start the Bernstein/continuation estimate at a positive time; comparison
with time translates bounds the time derivative from that time onward.
The coercive Bernstein estimate controls gradients for small viscosities;
on viscosity ranges bounded below, the uniformly parabolic estimates for
quadratic-gradient Hamiltonians give continuation. H has uniform quadratic
growth from its two-sided Hessian bounds and compact position variable.
The bounds here may depend on the fixed ε, g and H: the project lemma
does not assert a uniform-in-ε estimate for arbitrary data. Smooth
approximations of g, or the initial mild construction, retain a bounded
gradient down to t=0, without requiring g to be C².

For uniqueness, the difference of two solutions satisfies a linear
parabolic comparison inequality with bounded drift, obtained by integrating
DpF along the segment between their bounded gradients. Apply comparison
from positive times and pass to t=0 using continuity. Translating a solution
by an integer vector preserves the equation and initial datum; uniqueness
gives periodicity. This establishes precisely the classical, bounded-gradient
solution class in the target. In particular the note's informal barriers
g±Ct/ε cannot be used directly for nonsmooth g; constant barriers and
positive-time smoothing give the correct argument.

## Dependence, vacuity and boundary cases

The witness depends on L,ε,g; no bound independent of ε or a unique
extension outside the slab is asserted. Every predicate field in the
conclusion is a conclusion to prove, not an assumption smuggling in
existence. No ε=0 is allowed, and ε³>0 makes the diffusion genuinely
parabolic. No derivative of the Lipschitz datum at t=0 is required.

For L=‖v‖²/2, θ=1, g=0 the function w=0 is a concrete solution and
Φ=‖p‖⁴/8. For n=0, write L=ℓ: H=−ℓ and the unique solution on the
slab is w(t)=g+ℓt/ε, bounded with zero spatial gradient. This proves
the zero-dimensional extension. There is no junk integral in the target.
No weak-compactness, support or duality shortcut is used.

Verdict: PASS
The explicitly disclosed auxiliary extension is mathematically justified
and the current Lean expresses the note's existence and slab uniqueness
with the recorded coercivity correction. It is not a proof-status pass.
