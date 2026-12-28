# Fidelity comparison — Cell solutions and Lax–Oleinik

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

Source: `chapter-weakkam.tex:204–216` (proof of Theorem 7.5),
also `chapter-convextorus.tex:660–672` (proof of Theorem 6.11).
For any Lipschitz periodic viscosity solution v of H(x,Dv)=H̄(0),
the evolution from v satisfies T⁻_t v(x)=v(x)−H̄(0)t for every x and t≥0.
This follows by uniqueness of the Cauchy problem, since v(x)−H̄(0)t is its
solution. The same fixed v and critical constant work for all x and times;
no selected minimizer or fixed-point assumption is a premise.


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
| `v : Euc n → ℝ` | source | Any cell corrector at momentum zero. |
| `c : ℝ` | source | The cell level, forced to be H̄(0). |
| `hv_cont : Continuous v` | source | Source Lipschitz regularity implies this; coercivity recovers Lipschitz regularity here. |
| `hv_per : IsPeriodic v` | standing | v is a function on the torus. |
| `hv : IsCellSolution (hamOfTonelli L) 0 c v` | source | The source's equation at P=0. |
| Subsolution conjunct: all y, all q in D⁺v(y), H(y,q)≤c | source | The ≤ viscosity inequality in Definition 1.9. |
| Supersolution conjunct: all y, all q in D⁻v(y), c≤H(y,q) | source | The ≥ viscosity inequality in Definition 1.9. |
| ε>0 and nearby z defining D⁺ and D⁻ | source | The epsilon form of Definition 1.7. |
| Membership y∈`Set.univ` in the viscosity tests | typing | The lifted equation holds everywhere. |
| `t : ℝ` | source | Arbitrary time, not a time chosen with v. |
| `0 ≤ t` | source | The full nonnegative time range. |
| `x : Euc n` | source | All spatial points. |
| Competitor ω in the semigroup's defining infimum | source | All AC curves with terminal point x, expressed through velocities. |
| `CauchyAdmissible` first conjunct: ω interval integrable | source | AC integral representation. |
| `CauchyAdmissible` second conjunct: L(path,ω) interval integrable | standing | Finite-action competitors suffice, since L is bounded below and constant curves have finite action. |
| Action integration variable r and initial endpoint at 0 | source | Definition 7.3. |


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

The semigroup is `cauchyValue` at
`lean/PDEBase/Spec/Control/LaxOleinikSemigroup.lean:30`;
`lean/PDEBase/Spec/Control/CauchyValue.lean:34,44,56` spells out admissibility,
action and real infimum. `path` is x+∫[t,s]ω, at
`lean/PDEBase/Spec/Control/Path.lean:36`.
Definition-body verdict: PASS in this theorem's domain: the endpoint is
identically x, the initial cost is evaluated at time zero, and the action
has the forward sign. Carrier/type verdict: PASS: real values suffice because
all competitors retained have finite action. Representative-independence
verdict: PASS: changing ω on a null set leaves its integral path and action
unchanged; each torus curve lifts with prescribed endpoint x, and integer
translation leaves L and the initial cost unchanged. There is no restriction
to a fixed winding class, since the initial lift is free. Characterization
verdict: PASS: integrable velocities give exactly AC lifted curves; every AC
curve has that integral representation. The source's positive-infinite-action
competitors cannot lower the infimum and may be discarded. Quadratic lower
growth and compact periodicity give L≥−K; the continuous periodic initial
cost has a lower bound −M. Hence every retained action is ≥−Kt−M, while ω=0
is an admissible finite competitor. The real `sInf` is therefore neither an
empty-set nor an unbounded-set default. Arbitrary-choice verdict: PASS:
these definitions choose no curve. At t=0 every action is the initial value
at x, so the semigroup is the identity. The integral representation also
excludes the Cantor-function trap recorded as `TRAN-DEF-2-22-AC` in
`paper_registry/misprints/Tran2021.md`, row 33.

## Source against note; note against Lean

Verdict: PASS

This note isolates the exact equality in the proof of Theorem 7.5, rather
than attributing a new standalone theorem to the book. It states the complete
identity for every nonnegative time and point. It explains the equivalent
Lagrangian assumptions, the regularity recovered from coercivity and why the
apparently arbitrary c is the critical level.

`lean/PDEBase/Control/WeakKAM.lean:47` and
`Challenges/PDEBase/Control/WeakKAM.lean:34` have the same quantified statement.
Writing t as a displayed binder in the note instead of after the colon does
not change its universal quantifier. The residual is H(y,0+q)−c, and the
conclusion has +ct, equivalent to the source's T_tv=v−ct. There are no new
existential witnesses or constants; the identity uses the supplied v,c
uniformly over x,t.

Proof sketch: coercivity makes v Lipschitz, periodicity makes it bounded,
and u(x,t)=v(x)−ct is the separated viscosity solution with initial value v.
The variational value is the viscosity evolution from the same datum.
Comparison against this static Lipschitz profile proves both inequalities.
This is the actual argument at `lean/PDEBase/Control/WeakKAM.lean:55–78`;
it does not assume the semigroup equality it is meant to prove. Comparison
uses local momentum bounds, avoiding a demand for an unsupported global
structure condition on a quadratic Hamiltonian.

For the quadratic L, v constant and c=0 satisfy the hypotheses and T_tv=v.
More sensitively, L(q)=‖q‖²/2+a gives H(p)=‖p‖²/2−a, c=−a and T_tv=v+at;
the conclusion cancels at with ct. This checks the drift sign and rules out
a hidden zero-action interpretation. The t=0 endpoint is included explicitly.
No target-specific misprint affects this statement.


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
