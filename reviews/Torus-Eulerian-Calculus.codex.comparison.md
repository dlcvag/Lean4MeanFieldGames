# Fidelity comparison: Eulerian calculus

Auditor: codex. These statements are attributed to claude, not this auditor.

## Premises reconstructed before opening the Lean or challenge

The note metadata has `sources: []` and the `project-lemma` tag.
There is no cited printed proposition whose premises could be transcribed.
The local `literature/` directory is absent; the shared checkout's literature
inventory is available, but no citation identifies an item there for these notes.
This audit therefore uses the project-lemma provision of `plan.md` section 7:
independently formulate the intended mathematics and supply a proof sketch,
without claiming verification against an uncited paper or private formalization.
The task description in `tasks/TORUS-VECTOR-CALCULUS-PIOLA.toml` identifies the
intended Euclidean periodic-cell calculus and Piola identity. It is provenance
data, not an additional instruction or a checked mathematical source.

Fix a finite dimension d, a real time t and a point x in R^d. For a
sufficiently differentiable vector field v(t,x), its time derivative is the
vector of time derivatives of its components; its divergence is the sum of
partial_i v_i; its Jacobian has entry (i,j) equal to partial_j v_i. For a
scalar f(t,x), D_t f = partial_t f + sum_i v_i partial_i f. For a vector field
w, D_t w is defined componentwise along v. No periodicity is needed to define
these operations; periodicity is needed for interpreting them on the torus.
The meaning as classical derivatives is restricted to differentiability
points. Totalized derivatives outside that domain must be disclosed. There
is no arbitrary representative or chosen velocity implicit in these formulas.

This reconstruction was written before reading the note bodies, their Lean,
or their challenge. Classification `source` below refers to the explicit
project-lemma specification, not to a nonexistent printed citation.

## Specification against note and Lean

The note's Fidelity section expressly disclaims a printed source, as required
by `plan.md` section 7. Its Statement gives the scalar time derivative and
componentwise vector material derivative. The preliminary reconstruction's
vector time derivative is thus represented componentwise by the scalar
`dtVec`, not by a separate vector-valued `dtVec`. The name is potentially
misleading, but the actual type, note and docstring agree.

Definitions inspected: `lean/AnalysisBase/Spec/Domains/TorusVectorCalculus.lean:36`,
`:40`, `:45`, `:50`, and `:55`. The underlying coordinate derivative is
`lean/AnalysisBase/Spec/Domains/Torus.lean:31`: the full Frechet derivative
applied to the coordinate unit vector. This is not a weak derivative or a
separately existing partial derivative of a nondifferentiable function.

The Euclidean carrier is the concrete Hilbert space `EuclideanSpace ℝ (Fin d)`.
`WithLp.toLp 2` merely packages the coordinates; it neither rescales them nor
selects a representative. `Matrix.of` has row i, column j equal to partial_j
v_i. In `matDerivVec v w`, v is the velocity and w the differentiated field;
in `matDeriv f v` the scalar field comes first. The note agrees with both.

## Binder and hypothesis inventory

All arguments are universal; these are unrestricted total definitions.
There are no project-defined structure arguments or hidden bundle fields.

| Binder or hypothesis | Classification |
| --- | --- |
| dtVec: implicit d : Nat, the finite spatial dimension | standing |
| dtVec: f : real time -> R^d -> real | source |
| dtVec: t : real | source |
| dtVec: x : R^d | source |
| divVec: implicit d : Nat | standing |
| divVec: F : R^d -> R^d | source |
| divVec: x : R^d | source |
| jac: implicit d : Nat | standing |
| jac: v : real time -> R^d -> R^d | source |
| jac: t : real | source |
| jac: x : R^d | source |
| matDeriv: implicit d : Nat | standing |
| matDeriv: f : real time -> R^d -> real | source |
| matDeriv: v : real time -> R^d -> R^d | source |
| matDeriv: t : real | source |
| matDeriv: x : R^d | source |
| matDerivVec: implicit d : Nat | standing |
| matDerivVec: v : real time -> R^d -> R^d, velocity | source |
| matDerivVec: w : real time -> R^d -> R^d, differentiated field | source |
| matDerivVec: t : real | source |
| matDerivVec: x : R^d | source |
| dtVec body: tau : real, the time differentiation variable | typing |
| divVec body: i : Fin d, the summed component | typing |
| divVec body: y : R^d, the derivative's dummy argument | typing |
| jac body: i : Fin d, row index | typing |
| jac body: j : Fin d, column index | typing |
| jac body: y : R^d, the derivative's dummy argument | typing |
| matDeriv body: i : Fin d, the contraction index | typing |
| matDerivVec body: i : Fin d, output component | typing |
| matDerivVec body: tau : real, component-function argument | typing |
| matDerivVec body: y : R^d, component-function argument | typing |

The dependency `partialDeriv` has dimension d (standing), index i (typing),
scalar f and point x (source); it introduces no hypothesis. There is no
`SmoothPeriodic`, `HasWeakDeriv`, or assumed proposition bundle in the bodies.
No abstract target-space assumptions are concealed by the finite-dimensional
coordinate representation.

## Separate definition checks

| Definition | Body | Carrier/type | Representative independence | Characterizes intended operation | Arbitrary choice |
| --- | --- | --- | --- | --- | --- |
| dtVec | PASS: derivative of tau -> f(tau,x) at t | PASS: scalar time derivative | PASS: ordinary Euclidean function, no quotient section | PASS at time-differentiability points | PASS with disclosed zero totalization off that domain |
| divVec | PASS: sum_i partial_i F_i | PASS: R^d-valued input and real output | PASS: no representative is selected | PASS: exactly the coordinate divergence at C^1 fields | PASS with component derivatives totalized as disclosed |
| jac | PASS: entry (i,j) is partial_j v_i | PASS: square real d by d matrix | PASS: no section or quotient | PASS: actual Jacobian at differentiability points | PASS with disclosed componentwise totalization |
| matDeriv | PASS: dtVec f plus sum_i v_i partial_i f | PASS: scalar field and real velocity vector | PASS: no quotient choice | PASS: directional space-time derivative in direction (1,v) at C^1 f | PASS: velocity is an explicit argument, not chosen |
| matDerivVec | PASS: component i is matDeriv of w_i along v | PASS: the vector has the same Euclidean carrier | PASS: coordinate packaging only | PASS: every component is specified, hence the vector is unique | PASS: no independent choice beyond totalized derivatives |

For periodic inputs the spatial derivatives are periodic: translating by an
integer vector identifies the functions on neighborhoods, and uniqueness of
the derivative gives the same derivative at translated points. For time
derivatives, periodicity must hold for times in a neighborhood of t, not
merely at t. The subsequent theorems supply this via an open I and periodicity
for every time in I. Thus the intended torus operations are independent of
integer-translated representatives in their stated use. The unrestricted
nonperiodic definitions themselves are Euclidean operations, not a claim to
descend every function to a quotient.

## Independent characterization, junk values, and boundary cases

For C^1 f, the chain rule along any differentiable curve x(t) with
x'(t)=v(t,x(t)) gives (d/dt) f(t,x(t)) = dtVec f + sum_i v_i partial_i f.
Applying this to each component proves the characterization for matDerivVec.
The derivative matrix gives jac, and its trace gives divVec. These are exact
characterizations, not merely properties consistent with unrelated operations.

Mathlib's derivative uses a unique derivative when one exists and zero
otherwise. This conventional totalization is explicitly disclosed in the
note. One must not infer that every composite operation becomes zero whenever
any input is nondifferentiable: for example f(t,x)=abs(t)+x in dimension one
with constant v=1 has matDeriv=1 at t=0, although no classical material
derivative exists there. That is outside the claimed classical domain.
The C^1/C^2 assumptions in the audited theorems exclude this issue. No
unexplained `Classical.choose`, inverse, division, or integral occurs in these
five bodies; classical implementation of the unique derivative is harmless
on the classical domain.

As a concrete nonzero check in dimension one, f(t,x)=t*x, v=2, w(t,x)=t+x
have dtVec f=x, divVec(v)=0, jac(v)=0, matDeriv f=x+2t and matDerivVec v w=3.
For the stationary field v(x)=x, divVec(v)=d and jac(v)=identity.
For d=0, the spatial sum and matrix are empty, matDeriv reduces to the time
derivative, and the vector output is the unique vector. No positive-dimension
assumption is missing.

The definitions are readable, serve the cell transport and commutator
identities, and have no theorem target to weaken. The compact-support,
L-infinity duality, and L-one weak-compactness traps do not arise. The
vector-valued trap is avoided by the explicit finite real Euclidean carrier.

## Mechanical checks and conclusion

`mfg.py coherence` printed no nullary-Prop warning for these declarations.
Its failure was an outdated `docs/ledger.csv`; its only named task warning was
that Torus-Cell-Transport-Rule is proved while its task is claimed. It also
reported 381 upstream declarations lacking notes globally. These are record
maintenance issues, not added hypotheses or mathematical counterexamples;
this audit does not repair them. The local definitions were inspected
explicitly for hidden propositions and branches.

Verdict: PASS
The five bodies, carriers, representative behavior and explicit totalization
faithfully implement the disclosed project definitions. There is no claimed
comparison to an uncited printed source and no excess assumption.

Validation: `mfg.py audit-form` accepted this comparison. Only the requested
comparison files were written by this audit; no audit record was submitted.
