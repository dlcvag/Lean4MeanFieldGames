# Fidelity comparison — Weak KAM theorem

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

Source: `chapter-weakkam.tex:16–29,196–216`, Theorem 7.5.
For every Hamiltonian with the standing hypotheses there exist a continuous
periodic function v₋ and one real constant c such that
T⁻_t v₋(x)+ct=v₋(x) for every x and every t≥0.
Both witnesses depend on H, and are chosen before x,t. Neither a cell solution
nor a fixed point is assumed. The source proof takes a Lipschitz cell solution
at momentum zero, and c=H̄(0), so Lipschitz regularity is available as well.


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
| Existential `v : Euc n → ℝ` | source | The backward weak KAM function, chosen before x and t. |
| Existential `c : ℝ` | source | One drift constant, chosen before x and t. |
| `Continuous v` | source | Exactly C(Tⁿ) in the source. |
| `IsPeriodic v` | standing | The periodic lift of a torus function. |
| `t : ℝ` | source | All evolution times after witnesses are fixed. |
| `0 ≤ t` | source | Includes zero. |
| `x : Euc n` | source | Pointwise form of the function equality. |
| Competitor ω in the semigroup's defining infimum | source | Every AC curve terminating at x. |
| `CauchyAdmissible` first conjunct: ω interval integrable | source | Integral representation of AC curves. |
| `CauchyAdmissible` second conjunct: L(path,ω) interval integrable | standing | Restricts to finite actions, without changing the finite source infimum. |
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

The Statement is the full conclusion of Tran Theorem 7.5. It assumes only the
Tonelli bundle and produces v,c. In particular, it does not smuggle a cell
solution, a minimizer, a fixed point, or a theorem-shaped Prop into hL.
The equivalent Lagrangian setup and lifted torus setting are disclosed in
Fidelity and justified above. Continuous regularity, existential c and the
whole range t≥0 agree with the source.

The target `lean/PDEBase/Control/WeakKAM.lean:86` matches
`Challenges/PDEBase/Control/WeakKAM.lean:48` and the note's Statement.
Its order is ∀L satisfying hL, ∃v, ∃c, ∀t≥0, ∀x. Thus v,c may depend on L
and dimension, but never on the later time or position. No normalization or
uniqueness of v is claimed. No quantitative constant with forbidden parameter
dependence occurs. Pointwise equality is the source's equality of functions.

Proof sketch: duality gives a periodic coercive Hamiltonian. Vanishing discount
and a common Lipschitz estimate yield a periodic cell solution v at momentum
zero, at the critical level c. Its viscosity evolution is v−ct, so the
cell-to-semigroup identity gives the conclusion. The code at
`lean/PDEBase/Control/WeakKAM.lean:94–96` obtains v,c from
`exists_lipschitz_cell_solution` and applies the preceding theorem. The
source uses precisely this route; the headline result is not replaced by
an abstract fixed-point lemma whose application remains assumed.

For L(q)=‖q‖²/2+a, v=0 and c=−a satisfy the statement, since T_t0=at.
For arbitrary v,c the identity need not hold; the conclusion is substantive.
The infimum's nonempty bounded-below range, proved above, prevents a fake
fixed point from default zero values. Time zero is retained. The proof's
choice of a cell solution does not make the theorem's definition depend on
an arbitrary representative: the conclusion asks only existence. The
auxiliary effective Hamiltonian does not occur in this target's statement.
No target-specific misprint affects the printed theorem.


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
