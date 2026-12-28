# Fidelity comparison — Backward characteristics

Auditor: codex. Date: 2026-12-15.

## Source reconstruction (written before opening the note or Lean)

The source consulted is the local TeX of Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (2021), under `literature/books/Tran2021/`.
The literature directory is available in the main checkout, not this worktree.
No other system's comparison was read.

Standing setting: finite-dimensional Euclidean space and its unit flat torus;
functions on the torus are identified with integer-periodic lifts. The
Hamiltonian is jointly C² and periodic in position. There exists one θ > 0
such that θ I ≤ D²pp H(x,p) ≤ θ⁻¹ I for every position and momentum.
The Lagrangian is the ordinary Legendre dual
L(x,q) = sup_p (p·q − H(x,p)); it is finite, C², periodic in x and uniformly
convex, with two-sided quadratic growth. Solutions of the cell equation are
viscosity solutions, not merely almost-everywhere solutions.

Source: `chapter-convextorus.tex:617–697`, especially Theorem 6.11
at lines 645–656 and its standing hypothesis at lines 628–640.
For every fixed momentum p and every Lipschitz periodic viscosity solution v
of H(x,p+Dv)=H̄(p), and for every endpoint x, there exists a C¹ lifted curve
ξ:(−∞,0]→ℝⁿ with ξ(0)=x. For all t₂<t₁≤0,
p·ξ(t₁)+v(ξ(t₁))−p·ξ(t₂)−v(ξ(t₂))
= ∫[t₂,t₁] (L(ξ,ξ′)+H̄(p)).
The curve can depend on H,p,v,x; it is a single curve for all pairs of times.
Neither the curve nor the critical value is an additional premise.


## Binder and hypothesis inventory

Every row classifies the indicated binder or logical component. Rows for
conclusions describe their source, not an extra hypothesis. The five fields
of the only project-defined hypothesis structure are expanded individually.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ`, Euclidean space `EuclideanSpace ℝ (Fin n)` | standing | The finite-dimensional flat torus setting; the harmless zero-dimensional case is checked below. |
| `θ : ℝ` | standing | The uniform Hessian constant, fixed before all spatial and velocity variables. |
| `L : Euc n → Euc n → ℝ` | standing | Appendix D's real-valued Lagrangian; equivalent Legendre description of Chapters 6–7's Hamiltonian. |
| `hL : IsPeriodicTonelli L θ` | standing | Exactly the bundle expanded in the next five rows, not an assumed existence theorem. |
| `hL.theta_pos : 0 < θ` | standing | Strict positivity in the source's Tonelli display. |
| `hL.periodic : ∀ q, IsPeriodic (L · q)` | standing | For every velocity q, position lives on the unit torus. |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | standing | Joint C² regularity, not just separate smoothness. |
| `hL.hess_lower : ∀ y q w, θ * ‖w‖² ≤ D²vv L(y,q)[w,w]` | standing | Uniform lower bound, for every position, velocity and direction. |
| `hL.hess_upper : ∀ y q w, D²vv L(y,q)[w,w] ≤ θ⁻¹ * ‖w‖²` | standing | Uniform upper bound with the same positive θ. |
| Integer-shift binders `k : Fin n → ℤ` and `y : Euc n` inside each `IsPeriodic` | standing | All integer shifts and all positions are quantified, as required to descend to the torus. |
| `p : Euc n` | source | Arbitrary fixed cell momentum of Theorem 6.11. |
| `v : Euc n → ℝ` | source | The given cell corrector. |
| `c : ℝ` | source | The cell level H̄(p), expressed as a parameter forced by the solution hypothesis. |
| `hv_cont : Continuous v` | source | Implied by source Lipschitz regularity; the converse regularity needed here follows from coercivity. |
| `hv_per : IsPeriodic v` | standing | The cell corrector is defined on the torus. |
| `hv : IsCellSolution (hamOfTonelli L) p c v` | source | The source cell equation. |
| Subsolution conjunct: all y, all q in D⁺v(y), H(y,p+q)≤c | source | Definition 1.9, not differentiability of v. |
| Supersolution conjunct: all y, all q in D⁻v(y), c≤H(y,p+q) | source | Definition 1.9, with the opposite test inequality. |
| ε>0 and nearby z in the definitions of D⁺ and D⁻ | source | Definition 1.7's first-order limsup/liminf, in epsilon form. |
| Membership y∈`Set.univ` in the viscosity tests | typing | The PDE holds everywhere in the lift. |
| `x : Euc n` | source | Arbitrary endpoint lift. |
| Existential `ξ : ℝ → Euc n` | source | One backward curve; its values after zero are unused. |
| `ξ 0 = x` | source | Prescribed endpoint. |
| `ContDiffOn ℝ 1 ξ (Iic 0)` | source | C¹ on the closed negative half-line, including the one-sided endpoint. |
| `t₂ : ℝ` | source | Arbitrary earlier calibration time. |
| `t₁ : ℝ` | source | Arbitrary later calibration time. |
| `t₂ < t₁` | source | Strict order as printed. |
| `t₁ ≤ 0` | source | Includes zero, as printed. |
| Integration variable t∈[t₂,t₁] | source | The source action along the curve. |


## Shared definitions, equivalence and non-vacuity

`IsPeriodicTonelli` is read at
`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`, and `IsPeriodic` at
`lean/AnalysisBase/Spec/Domains/Torus.lean:27`.
Definition-body verdict: PASS. Its five fields say precisely periodicity,
joint C² smoothness and the two Hessian inequalities. Carrier/type verdict:
PASS: Euclidean inner products and norms, with no implicit sup-norm change.
Representative-independence verdict: PASS: integer translation leaves L
unchanged; derivatives of the lift transform accordingly. Characterization
verdict: PASS under the stated setting, not just one implication of Tonelli
convexity. Arbitrary-choice verdict: PASS: neither predicate makes a choice.
C² makes both `fderiv` occurrences genuine derivatives; `theta_pos` prevents
inverse-of-zero in the upper bound.

Switching from H to L loses no mathematical cases. For fixed y, the quadratic
lower bound makes L(y,q)−p·q coercive, so it attains a minimum. Strict convexity
makes its minimizer unique and gives DvL(y,q)=p. The invertible velocity Hessian
and the inverse function theorem give a C¹ inverse q(y,p). Consequently the
Legendre transform is C², with D²pp H=(D²vv L)⁻¹ and the same reciprocal
bounds; periodicity is inherited. Applying the same construction to H
recovers L. This checks the equivalence independently of the availability of
a formal converse theorem. It is a change of equivalent data, not a new
assumption justified by a claimed implementation.

For non-vacuity take L(y,q)=‖q‖²/2, θ=1. All five fields hold in every finite
dimension. The statements do not assert these fields for arbitrary θ. For
n=0 the space is a point, L has one value a, all velocities vanish, H=−a,
the action is at, and the cell level is c=−a. Thus the same conclusions hold
in that endpoint without an empty-space or dimension-default trick.

All cited source locations were checked in the local TeX. The bibliography
key `tranHamiltonJacobiEquationsTheory2021` identifies the 2021 AMS book,
Graduate Studies in Mathematics 213, in `bibliography/mfgv10_nn.bib:16365`.

`hamOfTonelli` and its inverse `velOfMom` are at
`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:114` and line 105;
`DvL` is `gradient (L y)` at `lean/PDEBase/Spec/Control/Action.lean:41`.
Definition-body verdict: PASS under hL: p·q−L(y,q) at the unique inverse
velocity is the finite supremum. Carrier/type verdict: PASS (real values
and Euclidean velocities). Representative-independence verdict: PASS by
periodicity and uniqueness. Characterization verdict: PASS by the preceding
coercivity/strict-convexity argument, also realized in
`lean/PDEBase/Control/MinimizerRegularity.lean:217` and line 234.
Arbitrary-choice verdict: PASS under hL: although `velOfMom` literally uses
`Classical.choose` and an `else 0`, a solution always exists and is unique.
The fallback is unreachable; no claim is made for arbitrary non-Tonelli L.

`IsCellSolution` at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:53`
unfolds to a static viscosity solution of H(y,p+q)−c=0 on all of Euclidean
space. Its two conjuncts use Fréchet supergradients for ≤0 and subgradients
for ≥0 (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:76`, line 90,
and line 103). Definition-body verdict: PASS, with the correct signs and
momentum shift. Carrier/type verdict: PASS. Representative-independence
verdict: PASS for periodic v. Characterization verdict: PASS: the epsilon
neighborhood definitions at lines 47 and 61 are precisely the first-order
limsup/liminf tests of Tran Definition 1.7; at y=x the inequality is automatic,
and away from x division by the positive distance gives the usual quotient.
On `Set.univ` these are ambient differentials. Tran Definition 1.9,
`literature/books/Tran2021/chapter1-HJ.tex:475–486`, supplies exactly the two
viscosity inequalities. Arbitrary-choice verdict: PASS: no choice or default
derivative of v is used. Continuity is supplied outside the predicate.
Empty differentials at particular points are normal for viscosity solutions,
not permission to replace the PDE by an a.e. derivative identity.

Coercivity bounds all supergradients of a continuous cell subsolution;
the viscosity cone comparison yields a global Lipschitz bound. Thus the
note's continuous periodic cell solution meets the source's Lipschitz premise.
Comparison of periodic solutions forces c=H̄(p). Neither this equality nor
Lipschitz regularity has been silently added as an assumed theorem.

## Source against note; note against Lean

Verdict: PASS

The note states all of Theorem 6.11, including arbitrary momentum p and one
curve that calibrates every ordered pair of nonpositive times. The switch
to L, the continuous corrector and the real lift are explained in its Fidelity
section and justified above. It does not replace the theorem with the p=0
case. The unasserted global velocity bound belongs to the source proof, not
the printed conclusion.

The target at `lean/PDEBase/Control/BackwardCharacteristics.lean:753` matches
`Challenges/PDEBase/Control/BackwardCharacteristics.lean:59` and the note's
Statement. The signs of both p·ξ terms and of +c in the integral are correct.
The witness ξ can depend on L,p,v,c,x; it is chosen before t₂,t₁, exactly as
in the source. θ is evidence of an admissible L, not a claimed universal
constant in the conclusion.

Proof sketch: at p=0 use T₁v+c=v and repeatedly choose minimizing unit arcs
backwards. Dynamic programming gives calibration on subintervals. Consecutive
arcs together minimize the two-unit action, so Tonelli regularity supplies
C¹ regularity across their junction. For general p replace L by L−p·q;
its Hamiltonian is H(y,p+q), and the fundamental theorem of calculus moves
the integral of p·ξ′ to the left side. This also checks the sign independently.

The derivative within `Iic 0` is genuine: C¹ and unique differentiability
of the half-line give a continuous velocity there. On each compact
[t₂,t₁], L(ξ,ξ′)+c is continuous, hence integrable. ξ's arbitrary extension
after zero cannot affect it. The proof explicitly establishes these facts
at `lean/PDEBase/Control/BackwardCharacteristics.lean:779` onwards.
For the quadratic witness, v=0, c=‖p‖²/2 and ξ(t)=x+tp give both sides
(t₁−t₂)‖p‖². This detects a reversed orientation or missing momentum term.

A nonblocking source-proof typo is visible at
`literature/books/Tran2021/chapter-convextorus.tex:690`: on the kth unit arc
the integrand printed with ξ(r), r∈[s,1], should use η(r)=ξ(−k+r).
For k=1, s=0 the printed expression even samples positive times outside
ξ's domain. The production module docstring already notes this, but the
misprint list does not record it. It does not affect the correctly stated
global identity. This review records it here; the requested file-only scope
prevents editing the misprint list.


## Mechanical checks and scope

`mfg.py coherence` completed: `coherence: 1598 notes, 0 problems`.
It printed no statement-specific warning and no argument-free Prop warning.
Its only advisory was the repository-wide count of 371 upstream declarations
without notes; that is not an additional hypothesis in this target.
Inspection of the unfolded statement found no fixed Prop that assumes the
result, no hidden minimizer or fixed-point premise, and no extra structure
field beyond those listed above.

The language is standard finite-dimensional periodic calculus. The four
known traps were checked: no compact-support/density assertion and no
L-infinity dual identification occur; vector targets are explicit finite
Euclidean spaces; action compactness uses the quadratic L² velocity bound,
not an invalid inference from mere L¹ boundedness to weak compactness.
This is a fidelity review of source, note, challenge and production statement;
no build, audit recording, approval, or git write was performed.
