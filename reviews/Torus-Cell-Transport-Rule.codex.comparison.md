# Fidelity comparison: Cell transport rule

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

For every finite d, take jointly C^1 scalar f and vector v on real
time times R^d, periodic in each spatial coordinate with period one, at every
time. For every t, differentiate the integral of f over Q=[0,1]^d:
(d/dt) integral_Q f = integral_Q (D_t f + f div v).
The auxiliary divergence theorem states integral_Q div v(t) = 0 for every
spatially C^1 periodic v(t). Periodicity makes opposite faces cancel; joint
regularity supplies a uniform local bound for differentiation under the
integral on compact Q. There is no continuity-equation assumption on f,
no sign condition, and no volume-preservation assumption on v.

This reconstruction was written before reading the note bodies, their Lean,
or their challenge. Classification `source` below refers to the explicit
project-lemma specification, not to a nonexistent printed citation.

## Specification against note and Lean

The note explicitly identifies both identities as project lemmas without a
printed source. The actual statement localizes time to an arbitrary open
I, with t in I, rather than assuming global time regularity as in the
preliminary reconstruction. The proof below is local in time and verifies
this formulation directly. No interval-connectedness assumption is needed.
Its half-open cell Q=(0,1]^d agrees with the preliminary closed cube up to a
Lebesgue null boundary for d>0; at d=0 both are the one-point space.

`lean/AnalysisBase/Domains/TorusVectorCalculus.lean:510` has precisely the
note's joint C^1, openness, periodicity and time-membership hypotheses, and
its conclusion has the plus sign before f div v. The auxiliary theorem at
`lean/AnalysisBase/Domains/TorusVectorCalculus.lean:450` assumes just a
spatially C^1 periodic field F. The corresponding challenge declarations are
at `Challenges/AnalysisBase/Domains/TorusVectorCalculus.lean:38` and `:31`;
their signatures agree with the implementations. The challenge imports
Mathlib and the specification, not the solution. Both targets are listed in
`Challenges/AnalysisBase/Domains/TorusVectorCalculus.json`.

## Binder and hypothesis inventory

Each row names a separate outer binder or hypothesis. The later rows expand
nested quantifiers and the only custom predicate. All are universal.

| Binder or hypothesis | Classification |
| --- | --- |
| Transport: implicit d : Nat | standing |
| Transport: f : real time -> R^d -> real | source |
| Transport: v : real time -> R^d -> R^d | source |
| Transport: I : Set real | source |
| Transport: hI, I is open | source |
| Transport: hf, jointly C^1 f on I times R^d | source |
| Transport: hv, jointly C^1 v on I times R^d | source |
| Transport: hf_per, every time in I has periodic f | source |
| Transport: hv_per, every time in I has periodic v | source |
| Transport: t : real | source |
| Transport: ht, t belongs to I | source |
| Divergence: implicit d : Nat | standing |
| Divergence: F : R^d -> R^d | source |
| Divergence: hF, F is C^1 everywhere | source |
| Divergence: hp, F is integer-periodic | source |
| hf_per: quantified time s : real | source |
| hf_per: premise s belongs to I | source |
| hv_per: quantified time s : real | source |
| hv_per: premise s belongs to I | source |
| IsPeriodic in hf_per: every integer vector k : Fin d -> Int | standing |
| IsPeriodic in hf_per: every spatial point y : R^d | standing |
| IsPeriodic in hv_per: every integer vector k : Fin d -> Int | standing |
| IsPeriodic in hv_per: every spatial point y : R^d | standing |
| IsPeriodic in hp: every integer vector k : Fin d -> Int | standing |
| IsPeriodic in hp: every spatial point y : R^d | standing |
| Conclusion: tau : real, argument of the differentiated integral | typing |
| Conclusion: x : R^d, each integration variable | typing |

`IsPeriodic g` unfolds to g(y+k)=g(y), with no additional field or assumption
(`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). There is no project-defined
structure or bundle in either statement. In particular, neither assumes a
`SmoothPeriodic` object with stronger smoothness, a flow, a continuity
equation, or the conclusion itself. `ContDiffOn` and `ContDiff` are Mathlib's
regularity predicates. `Function.uncurry` means joint, not separate, regularity.

## Definitions and independent proof sketch

The inspected specifications define `partialDeriv i g` as Dg applied to e_i,
`divVec F` as sum_i partial_i F_i, and `matDeriv f v` as partial_t f plus
sum_i v_i partial_i f. The real set integral uses Lebesgue volume restricted
to `euclideanCell d`, which is literally (0,1]^d. No quotient section or
representative is used. For periodic inputs the derivatives are invariant
under integer translations. All definitions have the intended carriers and
bodies; they contain no hidden premise or arbitrary choice of velocity.

For the auxiliary identity, each component F_i is C^1 and periodic.
Integrate partial_i F_i by Fubini, using the fundamental theorem of calculus
on [0,1] in the ith coordinate. Opposite face values agree, so each integral
is zero, and their finite sum is zero. The underlying C^1 coordinate lemma is
`lean/AnalysisBase/Sobolev/CylinderGreen.lean:357`; its stated regularity is
C^1, not a stronger smoothness assumption.

For the transport rule, fix t in open I and choose a closed time interval
around t contained in I. On this interval times [0,1]^d, partial_t f is
continuous and hence bounded. The bound is integrable on Q, so dominated
differentiation gives a genuine derivative equal to integral_Q partial_t f.
The product rule gives

    D_t f + f div v = partial_t f + div(f v).

At time t the field f v is C^1 and periodic. Apply the auxiliary identity
to show its divergence integrates to zero. This establishes the stated
identity without transporting f by any PDE. The implementation contains an
actual `HasDerivAt` result at
`lean/AnalysisBase/Domains/TorusVectorCalculus.lean:466`, so the displayed
`deriv` equality is not merely an equality of totalized junk values.

Every integrand is continuous on the closed spatial cube, hence integrable
on the measurable finite-volume half-open cell. C^1 regularity on an open
time-space neighborhood makes both `deriv` and `fderiv` classical at the
points used. Arbitrary values outside I do not affect the derivative at t.
There is no division by zero or nonintegrable integral.

## Vacuity, dependence, endpoints and target strength

Take d=1, I=real, f(t,x)=t+sin(2*pi*x), and v(t,x)=1. The derivative of the
cell integral is 1; the right integrand is 1+2*pi*cos(2*pi*x), whose integral
is also 1. This checks a nonzero result with a nonzero advective term.
For the auxiliary theorem, F(x)=sin(2*pi*x) has nonzero divergence pointwise
and zero integral, demonstrating actual periodic cancellation.

I may be empty, but then ht cannot be supplied; the theorem also has the
explicit nonempty examples above. At d=0 the divergence is the empty sum
and the transport rule is ordinary time differentiation on a one-point
space of mass one. No endpoint differentiability is claimed for t on the
boundary of I. Finite dimension ensures the needed completeness and
compactness; no general infinite-dimensional target is being smuggled in.

There are no existential constants or witnesses in either conclusion.
The auxiliary local bound depends on f, t, I and d, which is harmless because
it is used only inside the proof and does not weaken the conclusion.
Both statements are exactly the advertised identities, with ordinary
readable hypotheses. They do not substitute a support, duality, or weak
compactness lemma for the claimed transport rule; those known traps do not
apply.

## Mechanical checks and conclusion

`mfg.py coherence` printed: outdated `docs/ledger.csv`; a warning that this
note is proved but task TORUS-VECTOR-CALCULUS-PIOLA remains claimed; and a
global count of 381 upstream declarations without notes. These concern
records and documentation. It printed no nullary-Prop warning for either
target, and inspection of their custom definitions shows none. No records
were changed and no new compilation or kernel replay is claimed by this audit.

Verdict: PASS
Both identities, every quantifier and all regularity/periodicity hypotheses
match the note and challenge. The independent compactness and product-rule
argument rules out vacuity and junk-value proofs of the intended claims.

Validation: `mfg.py audit-form` accepted this comparison. Only the requested
comparison files were written by this audit; no audit record was submitted.
