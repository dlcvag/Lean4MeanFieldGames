# Fidelity comparison: Density-weighted cell transport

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

For every finite d, consider jointly C^1 real scalar functions m,f
and vector field v on real time times R^d, periodic in space. Assume the
continuity equation partial_t m + div(m v)=0 at every relevant time and
spatial point. Then, for every t, (d/dt) integral_Q m f = integral_Q m D_t f.
This is an algebraic conservation identity; neither positivity of m nor
normalization of its integral is required. Joint regularity and the compact
cell justify the integrals and their differentiation. No unspecified
constants or witnesses occur.

This reconstruction was written before reading the note bodies, their Lean,
or their challenge. Classification `source` below refers to the explicit
project-lemma specification, not to a nonexistent printed citation.

## Specification against note and Lean

The note explicitly says there is no printed source for this project lemma.
It localizes the preliminary global-time reconstruction to an arbitrary open
set I. All arguments below are local at t in I, so this is mathematically
valid without connectedness of I. Its half-open cell (0,1]^d is equivalent
for integration to the closed cube used in the reconstruction.

The full statement at
`lean/AnalysisBase/Domains/TorusVectorCalculus.lean:555` matches the note and
`Challenges/AnalysisBase/Domains/TorusVectorCalculus.lean:51`: joint C^1
regularity of m,f,v, spatial periodicity for all times in I, the pointwise
continuity equation on I times R^d, and the derivative of integral m*f equal
to integral m*D_t f. The equation is not assumed only almost everywhere,
and its flux is the pointwise scalar multiple m(t,y) v(t,y), not a constant
multiple evaluated at another point. The target is included in
`Challenges/AnalysisBase/Domains/TorusVectorCalculus.json`; the challenge
imports only Mathlib and the specification.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
| --- | --- |
| implicit d : Nat | standing |
| m : real time -> R^d -> real | source |
| f : real time -> R^d -> real | source |
| v : real time -> R^d -> R^d | source |
| I : Set real | source |
| hI, I is open | source |
| hm, m is jointly C^1 on I times R^d | source |
| hf, f is jointly C^1 on I times R^d | source |
| hv, v is jointly C^1 on I times R^d | source |
| hm_per, m is spatially periodic for every time in I | source |
| hf_per, f is spatially periodic for every time in I | source |
| hv_per, v is spatially periodic for every time in I | source |
| hCE, the pointwise continuity equation on I times R^d | source |
| t : real | source |
| ht, t belongs to I | source |
| hm_per: time s : real | source |
| hm_per: premise s belongs to I | source |
| hf_per: time s : real | source |
| hf_per: premise s belongs to I | source |
| hv_per: time s : real | source |
| hv_per: premise s belongs to I | source |
| IsPeriodic in hm_per: integer vector k : Fin d -> Int | standing |
| IsPeriodic in hm_per: point y : R^d | standing |
| IsPeriodic in hf_per: integer vector k : Fin d -> Int | standing |
| IsPeriodic in hf_per: point y : R^d | standing |
| IsPeriodic in hv_per: integer vector k : Fin d -> Int | standing |
| IsPeriodic in hv_per: point y : R^d | standing |
| hCE: time s : real | source |
| hCE: premise s belongs to I | source |
| hCE: every point x : R^d | source |
| hCE: y : R^d, flux-function argument | typing |
| Conclusion: tau : real, differentiated integral argument | typing |
| Conclusion: x : R^d, each integration variable | typing |

There are no project-defined structure arguments or hidden fields.
`IsPeriodic` is exactly invariance under integer translations, as defined
at `lean/AnalysisBase/Spec/Domains/Torus.lean:27`. Regularity is the ordinary
Mathlib `ContDiffOn` of the uncurried map; it is joint C^1. No positivity,
unit mass, invertibility of a flow, or already-proved transport identity is
hidden in a bundle. The word density denotes a real weight for this result;
allowing signed weights is explicit in the note and the algebra below.

## Definitions and independent proof sketch

`dtVec`, `divVec` and `matDeriv` in
`lean/AnalysisBase/Spec/Domains/TorusVectorCalculus.lean` have respectively
the bodies partial_t, sum_i partial_i of the ith component, and
partial_t + sum_i v_i partial_i. `partialDeriv` is the Frechet derivative
applied to a coordinate unit vector. The carriers are concrete real
Euclidean spaces; the measure is Lebesgue volume restricted to (0,1]^d.
No quotient representative or arbitrary choice enters the expression.

Fix t in I. C^1 regularity gives the product identity

    div(m v) = sum_i v_i partial_i m + m div v.

The continuity equation therefore yields D_t m = -m div v. Independently,
D_t(m f) = f D_t m + m D_t f. Apply the unweighted cell transport argument
to m f: dominated differentiation on a compact local time interval times
the closed cube justifies the time derivative, and integrating div(m f v)
gives zero by cancellation of periodic opposite faces. Hence

    (d/dt) integral_Q m f
      = integral_Q [D_t(m f) + m f div v]
      = integral_Q [m D_t f + f(-m div v) + m f div v]
      = integral_Q m D_t f.

This argument needs no sign or normalization assumption on m and assumes
no existence theorem for a flow. It verifies the stronger-than-global-time
local formulation directly, as required for an uncited project lemma.
The inspected implementation uses precisely these product rules and the
continuity equation at the arbitrary point x, not a weakened surrogate.

## Junk values, vacuity and dependence

C^1 regularity of m and f implies C^1 regularity of their product. On a
compact neighborhood of t times the closed cube, its time derivative is
continuous and bounded. Thus the integral has a genuine time derivative.
At t, m D_t f is continuous on the closed cube, hence integrable on Q.
All coordinate and time derivatives exist; neither side relies on the
zero fallback of a nonintegrable integral or nonexistent derivative.
There is no division and no representative chosen from a quotient.

A nontrivial continuity-equation example is d=1, I=real, v=1,
m(t,x)=2+sin(2*pi*(x-t)), and f(t,x)=t. The density is strictly positive,
nonconstant, periodic and translates with v. Here m_t+m_x=0, D_t f=1,
and both sides of the stated identity equal 2. Thus the hypotheses do not
force m=0 or a zero conclusion. This also checks the sign of the flux.
For d=0 the equation reduces to m_t=0 and the identity is the ordinary
product rule with that constraint. Empty I supplies no t with ht;
nonempty open sets supply the examples just given. No boundary time is
included without an open neighborhood.

There are no existential witnesses or constants in the conclusion. The
local domination bound may depend on m,f,t,I,d but is not asserted uniform
in any of them. Finite-dimensional real vector fields provide every target
space property needed; no Banach-space assumption is missing. There is
no compact-support density assertion, L-infinity duality identification,
or L-one weak-compactness assertion. The target is the full advertised
weighted transport rule, not only conservation of mass (the case f=1).

## Mechanical checks and conclusion

`mfg.py coherence` reported an outdated ledger and the claimed-task warning
for Torus-Cell-Transport-Rule, plus the global count of 381 upstream
declarations without notes. It emitted no warning specific to this
statement and no nullary-Prop warning for it. Direct expansion of the custom
predicates reveals no fixed proposition assumed as a hypothesis. The
record-maintenance issues were left untouched. This is a statement audit,
not a claim of a fresh build or replay.

Verdict: PASS
The note and challenge faithfully state the C^1 periodic conservation
identity, with the continuity equation and all its quantifiers intact.
The independent proof and positive nonconstant example exclude a vacuous
or junk-value interpretation.

Validation: `mfg.py audit-form` accepted this comparison. Only the requested
comparison files were written by this audit; no audit record was submitted.
