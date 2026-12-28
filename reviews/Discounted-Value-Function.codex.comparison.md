# Fidelity comparison: discounted control value function

Auditor: codex (OpenAI). Date: 2026-12-10.

## Source premises reconstructed before opening the note or Lean

For this comparison I first read Tran, *Hamilton--Jacobi Equations:
Theory and Applications*, Section 2.1,
`literature/books/Tran2021/chapter2-HJ.tex:43-72`, `:108-122`, and
`:130-136`, and wrote this reconstruction before opening the discounted
note, its Lean, or any prior comparison. This is the controlled-ODE value
function of Section 2.1, not the later Lagrangian representation formula
of Theorem 2.18. The ignored source directory is read from the main
checkout; its chapter source hash matches the registered hash in
`paper_registry/inventory/Tran2021-sources.sha256`.

The state space is R^n. V is a compact metric control space, implicitly
nonempty when minimizing over controls. The vector field
b:R^n times V -> R^n is jointly continuous, globally bounded, and globally
Lipschitz in its state variable, uniformly in v: there exists C>0 such
that |b(x,v)| <= C and |b(x_1,v)-b(x_2,v)| <= C |x_1-x_2| for all indicated
points and controls. Every control is a measurable map [0,infinity) -> V.
For every initial state x and control v there is a unique trajectory
starting at x, characterized by

y(t) = x + integral_0^t b(y(s),v(s)) ds for every t >= 0.

Its meaning is an absolutely continuous controlled ODE solution, with
its derivative equal to b(y,v) almost everywhere; bounded drift makes
the trajectory globally Lipschitz in time. The source explicitly uses
the integral identity rather than demanding a classical derivative at
every discontinuity of a measurable control.

Fix lambda>0. The real running cost f:R^n times V -> R is jointly
continuous, globally bounded, and globally Lipschitz in x uniformly in
v, again with a constant valid for all state/control points. For every
x and measurable v, J(x,v) is the integral from zero to infinity of
exp(-lambda s) f(y(s),v(s)). Boundedness and positive discount imply
absolute integrability and |J(x,v)| <= C/lambda. For every x, u(x) is
the infimum over all such controls of their costs. There is no claim
here that an optimal control exists. The Hamiltonian convexity standing
convention in the chapter is consistent with its subsequent control
Hamiltonian H(x,p)=sup_v(-b(x,v).p-f(x,v)); it is not an extra argument
to this definition. The source's viscosity theorem is subsequent and
is not part of the cost/value definitions being compared.

## Source against note, then note against Lean

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in
`bibliography/mfgv10_nn.bib:16356`, and the cited cost and value formulas
are present at the stated source lines. The note describes this specific
controlled problem, including optimization over controls and associated
trajectories, rather than confusing it with the Lagrangian problem later
in the chapter.

The Lean bodies are in
`lean/PDEBase/Spec/Control/DiscountedValue.lean:32` (`IsControlledTrajectory`),
`:42` (`discountedCost`), and `:50` (`discountedValue`). The cost is a
Lebesgue integral over `Ici 0`, with the correct negative discount exponent.
The value is `sInf` of the set of real costs of measurable controls and
integral trajectories from x. There is no challenge. The note's Statement
explicitly gives both the nonintegrable-cost zero convention and the
empty/unbounded-infimum zero convention. It also explicitly says that a
metric control space with its Borel sets is needed for identification
with the book, rather than presenting arbitrary sigma-algebras as an
unqualified generalization of the source.

The three conjuncts of `IsControlledTrajectory` were inspected rather
than treating the predicate as an opaque assumption. Continuity on
[0,infinity), local integrability of b(y,v), and the integral identity
are the intended controlled ODE. The second conjunct prevents a false
integral identity caused by a nonintegrable drift. The identity at zero
gives y(0)=x. On every finite interval it implies absolute continuity
and y'=b(y,v) almost everywhere, so it does not admit singular continuous
paths that have an integrable almost-everywhere derivative but are not
integral solutions.

To compare the two optimizations, restrict any global Lean control to
[0,infinity); under the source assumptions its trajectory on that
half-line is the unique source trajectory. Conversely a measurable
source control can be extended to all real times by a fixed control
value on negative times, for example its value at zero. Its source
trajectory can be extended arbitrarily to negative times. The extensions
do not alter any condition or cost on the nonnegative half-line.
Thus the sets of costs coincide. Strictly, uniqueness is on the
nonnegative half-line, not uniqueness of the entire extension to Real;
this is the source domain of the note's uniqueness explanation.
If "measurable" in the source uses the completed Lebesgue sigma-algebra,
a compact metric target is separable, so every such control has a Borel
measurable version almost everywhere. Changing a control on a null set
preserves the ODE integral and the discounted cost. The use of Lean's
Borel-measurable representatives therefore loses no source cost.

The setting needed to obtain a genuine value has not been smuggled into
a hidden structure. It is instead deliberately absent from the raw total
definition, with the consequences stated in the note. For the source
setting, continuity of f, continuity of y on the half-line and Borel
measurability of v give measurability of f(y,v); boundedness gives
|exp(-lambda s) f(y(s),v(s))| <= C exp(-lambda s). The right side is
integrable for lambda>0 and has integral C/lambda. Hence every source
cost is finite and lies in [-C/lambda,C/lambda]. Nonempty V and the
source existence theorem give at least one cost. Its real infimum is
therefore exactly the source infimum. This is a characterization proof,
not merely a demonstration that a particular candidate is consistent.

## Binder and hypothesis table

Every declared binder of the two definitions and their project-defined
trajectory predicate is listed below, including all three predicate
components and their quantified times. There are no further project
structures or bundles in their statement closure.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `discountedCost`: implicit `n : Nat` | standing | Index of the source's finite Euclidean state space. |
| `discountedCost`: implicit `V : Type u` | source | The control carrier; the source equips it with compact metric structure. |
| `discountedCost`: universe `u` | typing | Universe level of the control carrier. |
| `discountedCost`: `lam : Real` | source | Discount parameter; the source identification uses lam > 0. |
| `discountedCost`: `f : R^n -> V -> Real` | source | Running cost. |
| `discountedCost`: `y : Real -> R^n` | source | State trajectory, extended off the nonnegative half-line. |
| `discountedCost`: `v : Real -> V` | source | Control, extended off the nonnegative half-line. |
| `discountedCost`: integration variable `s : Real` | typing | Dummy time in the source discounted integral. |
| `discountedValue`: implicit `n : Nat` | standing | Finite Euclidean dimension. |
| `discountedValue`: implicit `V : Type u` | source | Control carrier. |
| `discountedValue`: universe `u` | typing | Universe level only. |
| `discountedValue`: `[MeasurableSpace V]` | standing | The source uses the control space's Borel measurability convention. The raw definition permits arbitrary sigma-algebras, but only its Borel specialization is identified with the source; the choice is mathematically substantive, as the countercheck below shows. |
| `discountedValue`: `b : R^n -> V -> R^n` | source | Controlled drift. |
| `discountedValue`: `lam : Real` | source | Discount parameter. |
| `discountedValue`: `f : R^n -> V -> Real` | source | Running cost. |
| `discountedValue`: `x : R^n` | source | Initial state at which the value is defined. |
| `discountedValue`: set-bound `r : Real` | typing | Candidate real cost in the image set. |
| `discountedValue`: existential `v : Real -> V` | source | Optimization over controls. |
| `discountedValue`: existential `y : Real -> R^n` | source | Optimization over associated trajectories; equivalent to the source's unique-trajectory convention on its domain. |
| `discountedValue`: `Measurable v` | source | Measurability of admissible controls. |
| `discountedValue`: `IsControlledTrajectory b x v y` | source | Restricts candidate curves to the controlled ODE; expanded below. |
| `discountedValue`: `r = discountedCost lam f y v` | typing | Describes the image set of costs. |
| `IsControlledTrajectory`: implicit `n : Nat` | standing | Finite Euclidean dimension. |
| `IsControlledTrajectory`: implicit `V : Type u` | source | Control carrier. |
| `IsControlledTrajectory`: universe `u` | typing | Universe level only. |
| `IsControlledTrajectory`: `b : R^n -> V -> R^n` | source | Source vector field. |
| `IsControlledTrajectory`: `x : R^n` | source | Source initial state. |
| `IsControlledTrajectory`: `v : Real -> V` | source | Prescribed control. |
| `IsControlledTrajectory`: `y : Real -> R^n` | source | Candidate controlled path. |
| `IsControlledTrajectory`: `ContinuousOn y (Ici 0)` | source | Continuity of an integral ODE solution; also follows from the remaining components. |
| `IsControlledTrajectory`: `t : Real` in its local-integrability component | source | Every finite terminal time. |
| `IsControlledTrajectory`: `0 <= t` in its local-integrability component | source | Nonnegative time domain. |
| `IsControlledTrajectory`: `IntervalIntegrable (fun tau => b (y tau) (v tau)) volume 0 t` | source | Ensures the source's local integral is genuine; automatic for its bounded continuous drift and measurable control along a continuous path. |
| `IsControlledTrajectory`: bound `tau` in the local-integrability component | typing | Dummy time variable. |
| `IsControlledTrajectory`: `t : Real` in its integral-identity component | source | Every finite terminal time in the ODE identity. |
| `IsControlledTrajectory`: `0 <= t` in its integral-identity component | source | Nonnegative time domain. |
| `IsControlledTrajectory`: `y t = x + integral_0^t b(y(tau),v(tau))` | source | The source's explicit definition of controlled solution. |
| `IsControlledTrajectory`: bound integration variable `tau` | typing | Dummy time variable. |

The missing source regularity and positivity hypotheses are not excess
assumptions: the bare definitions do not impose them or claim a PDE
result without them. The note explicitly identifies the domain of
mathematical agreement and the values outside it. The natural dimension
allows the one-point space R^0; the same cost formula remains meaningful
there and no nonzero-vector claim is made.

## Separate definition verdicts

| Definition | Body | Carrier or type | Independence of representatives | Characterizes the source | Arbitrary choice or junk dependence |
|---|---|---|---|---|---|
| `discountedCost` | PASS: correct exponential factor and half-line Lebesgue integral. | PASS: the source cost is real by boundedness and positive discount; the note describes the raw totalized real definition separately. | PASS: changing either input off the half-line changes nothing; almost-everywhere equal integrands have the same integral. | PASS under the source hypotheses, with the explicit integrability estimate above. | PASS on source inputs: no nonintegrability fallback is reached and no trajectory is selected by choice. The note expressly discloses the fallback outside that scope. |
| `discountedValue` | PASS: infimum of the measurable-control/trajectory cost set. | PASS: its source cost set is nonempty and bounded; the note discloses the real infimum's other cases. | PASS: different negative-time extensions yield identical costs; source control representatives equal almost everywhere give the same trajectory on the half-line and the same cost. | PASS: the two-way correspondence above gives the same complete set of cost values as the source. | PASS: no `Classical.choose` picks a trajectory or minimizer. Real `sInf` is canonical on source inputs and its fallback outside them is explicit. |
| `IsControlledTrajectory` (definition in the closure) | PASS: continuity, local integrability, and the source integral identity. | PASS: a parameterized proposition on concrete Euclidean curves. | PASS: negative-time extensions do not matter; null-set control changes preserve the identity. Continuous representatives of state curves equal almost everywhere on the half-line agree everywhere there. | PASS: precisely integral/absolutely-continuous ODE solutions, with the initial condition recovered at zero. | PASS: local-integrability guards exclude junk integral solutions; there is no chosen solution. |

## Vacuity, junk values, and known traps

A concrete source witness is V a singleton with its compact metric/Borel
structure, b=0, f=1, lambda=1, v constant and y(s)=x. It satisfies every
standing premise and has J=u=1. The stronger claim that all source data
have nonempty cost sets uses nonempty V and the source ODE existence
result; the definition itself does not assert existence. The note's
empty-set caveat correctly covers an empty V or missing trajectories
outside the source setting.

The important countercheck is the note's arbitrary-sigma-algebra example.
Take V={0,1} with its discrete metric but trivial measurable structure,
b=0, lambda=1, f(z,a)=1+a, and a subset A of [0,1] which is not Lebesgue
measurable. Its indicator v is measurable into the trivial sigma-algebra,
and y=x is a valid trajectory. If exp(-s)(1+v(s)) were Lebesgue measurable,
then multiplication by exp(s) and subtraction of 1 would make the
indicator measurable, a contradiction. Thus the raw Bochner integral
is zero. All genuine costs are between 1 and 2, and the constant control
zero has cost 1; permitting the junk candidate lowers the raw infimum
to zero. The note includes this failure mode explicitly and restricts
source identification to the Borel setting. It is therefore not a
counterexample to its current, qualified Statement.

Likewise f=1 and lambda=0 make the raw cost zero while the mathematical
infinite-horizon cost diverges; the note explicitly excludes this from
the book's regime. Under lambda>0 and bounded continuous f the proof at
`lean/PDEBase/Control/DiscountedValue.lean:230` establishes integrability
before the cost estimate at `:258`. The lower-bound proof at `:291`
uses that genuine estimate. These selected proofs were inspected. Their
explicit `[BorelSpace V]` premise confirms the correction discussed in
the note. There is no division in the audited definitions; division by
lambda only enters the justified estimate for positive lambda.

No `fderiv`, representative selection, or optimal-control attainment is
hidden in these definitions. As definitions they have no theorem
constants or existential conclusion witnesses with a possibly incorrect
dependence. The illustrative C/lambda bound depends only on the uniform
running-cost bound and the fixed discount, uniformly in x and v, as in
the source. The control and trajectory existential binders enumerate
admissible candidates; they do not choose a favorable optimizer.

The hypotheses and formulas have ordinary control-theory meanings.
The state space is finite-dimensional Euclidean, so vector integrability
has a complete target. The compact-support, L-infinity-duality and
weak-L1-subsequence traps do not arise. The note gives the full definition
of the source value, with its totalization clearly marked; it does not
substitute an auxiliary estimate for the later DPP or viscosity theorem.

## Mechanical warnings and validation

`mfg.py coherence` was run on this worktree. It reported no
statement-closure Prop warning for this definition. It did report that
the generated book page for `Discounted-Value-Function` differs from its
note, and also reported stale pages for `Front-Propagation-Constant-Speed`
and `Maximal-Subsolution-With-Vertex`; these made its exit status 1.
The first warning is material to publication: this verdict covers the
current vault note and Lean definitions inspected above, and does not
certify the stale generated page. The run also issued the project-wide
advisory about 436 upstream declarations without notes. No generated
page, audit record, or other source file was changed, and no fresh Lean
build is claimed.

Verdict: PASS

The controlled discounted cost and value agree with Section 2.1 on its
standing domain. The note now explicitly describes both integral and
infimum totalization and the Borel-measurability boundary, while the
trajectory predicate excludes junk ODE integrals. No excess hypothesis,
hidden fixed proposition, or undisclosed source-domain weakening remains.
