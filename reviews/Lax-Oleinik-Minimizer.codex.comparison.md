# Fidelity comparison — Lax–Oleinik minimizers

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

Source: `chapter-weakkam.tex:145–175`, following Definition 7.3,
and `appendix-minimizers.tex:15–51` (Theorem D.1 and its standing setup).
For every continuous periodic initial datum u₀, endpoint x and t>0,
there exists an absolutely continuous curve γ:[0,t]→Tⁿ with γ(t)=x attaining
T⁻_t u₀(x)=∫[0,t] L(γ,γ′)+u₀(γ(0)). Appendix D states Lipschitz g;
the explicit Chapter 7 assertion uses continuous u₀, and the proof via a
lower semicontinuous endpoint action plus g works for continuous g.
The curve depends on H,u₀,t,x. Infinite-action competitors cannot lower the
infimum; the constant competitor ensures finiteness. Regularity of minimizers
under the standing Tonelli hypotheses is developed in Appendix D.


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
| `K₀ : NNReal` | typing | Names a nonnegative Lipschitz bound; no numerical size is required. |
| `u₀ : Euc n → ℝ` | source | Initial cost. |
| `hu₀_lip : LipschitzWith K₀ u₀` | ruled (plan.md section 7, Restricted statements and project lemmas, 22 November 2026) | The Statement explicitly restricts to Lipschitz data, and Fidelity explicitly says the continuous-data Chapter 7 assertion is not fully covered; Appendix D itself uses Lipschitz g. |
| `hu₀_per : IsPeriodic u₀` | standing | Initial cost is a function on the torus. |
| `t : ℝ` | source | Fixed horizon. |
| `ht : 0 < t` | source | Positive horizon of Appendix D and the regularity assertion. |
| `x : Euc n` | source | Prescribed final point, with a chosen lift. |
| Existential `ω : ℝ → Euc n` | source | Velocity of the attained AC minimizer; only its values on the time interval matter. |
| `CauchyAdmissible` first conjunct: ω interval integrable | source | AC integral representation of the minimizer and competitors. |
| `CauchyAdmissible` second conjunct: L(path,ω) interval integrable | standing | Finite minimum, with positive-infinite-action competitors harmlessly omitted. |
| Equality T_t u₀(x)=cauchyAction L u₀ x t ω | source | Attainment, not approximate minimality. |
| `ContDiffOn ℝ 1 (path x t ω) (Icc 0 t)` | source | The C¹ minimizer used in Theorem 6.11; Appendix D gives C². |
| a.e. binder r with respect to volume restricted to `Ioc 0 t` | source | Velocity agrees with the derivative almost everywhere; endpoints have zero measure. |
| `ω r = derivWithin (path x t ω) (Icc 0 t) r` | source | Identifies the velocity used in the action with the curve derivative. |
| Competitor ω′ quantified in the defining infimum | source | Every finite-action AC competitor ending at x. |
| Integration variable r∈[0,t] in cauchyAction | source | The source action integral. |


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

This is an explicitly restricted Lipschitz-data result, permitted by the
22 November ruling in plan.md section 7. The Statement names that restriction
and the Fidelity section expressly disclaims the full continuous-data
existence assertion. Appendix D's standing initial datum is Lipschitz. The
note adds exactly the C¹ regularity needed by Theorem 6.11, a consequence of
Appendix D, Theorem D.6 (`appendix-minimizers.tex:210–214`), which gives C².
It does not purport to state all of D.6. The note's claim that regularity
“needs” Lipschitz initial cost is stronger wording than the source establishes:
Lipschitz is its standing setup, not an asserted necessary condition. This
wording does not change the explicitly restricted and true target.

`lean/PDEBase/Control/BackwardCharacteristics.lean:137` and
`Challenges/PDEBase/Control/BackwardCharacteristics.lean:38` match the three
items of the note. The endpoint condition is built into path, not missing:
path x t ω t=x+∫[t,t]ω=x. The minimizer may depend on L,u₀,t,x; the statement
claims no uniform choice over endpoints or times and no uniform speed constant.
The numerical Lipschitz bound K₀ is only evidence for the supplied datum.

Proof sketch: bounded periodic u₀ and a constant competitor bound the
minimizing actions. Quadratic coercivity bounds minimizing velocities in L².
Translate lifts by integer vectors as needed to control positions, take a
weak L² subsequence and a uniformly convergent path subsequence, and apply
convex lower semicontinuity. The continuous initial cost passes to the limit.
The minimizer also minimizes with its endpoints fixed, so Euler–Lagrange
regularity gives C², hence C¹. Finite-action L¹ competitors automatically
belong to L² by the quadratic lower bound, which bridges the action spaces.
The implementation explicitly performs that bridge and the infimum comparison
at `lean/PDEBase/Control/BackwardCharacteristics.lean:151–189`.

For L(q)=‖q‖²/2 and u₀=0, ω=0 attains the value zero at every x,t>0, and
the path is constant C¹. For L(q)=‖q‖²/2+a its action is at, so a bogus
zero integral would be detected. Admissibility protects both integrals from
junk values. `Icc 0 t` has unique derivatives, including one-sided endpoints;
`Ioc` instead of `Icc` makes no a.e. difference. At t=0 a constant path gives
the identity trivially; the note explains this omitted degenerate horizon,
and no positive-time case is lost. This is actual attainment and regularity,
not a conditional assertion assuming that a minimizer already exists.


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
