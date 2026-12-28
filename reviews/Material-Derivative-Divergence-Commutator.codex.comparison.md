# Fidelity comparison: Material derivative/divergence commutator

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

For every finite d and every jointly C^2 vector field v(t,x), at each
real time t and point x in R^d,
D_t(div v) = div(D_t v) - sum_(i,j) (partial_j v_i)(partial_i v_j).
The last sum is trace((Dv)^2), not the sum of squares of all Jacobian entries.
Commuting time and space, and pairs of spatial derivatives, requires C^2
regularity. No periodicity, flow existence, injectivity, or divergence-free
hypothesis is needed. Every variable is universal; no constants or witnesses
are introduced.

This reconstruction was written before reading the note bodies, their Lean,
or their challenge. Classification `source` below refers to the explicit
project-lemma specification, not to a nonexistent printed citation.

## Specification against note and Lean

The note's Fidelity section explicitly calls this a project lemma without a
printed source. It localizes the preliminary all-time C^2 assumption to
I times R^d for an arbitrary open I, with t in I. This is legitimate because
the calculation is entirely local at (t,x), as shown below. There is no
unrecorded specialization of a printed theorem.

`lean/AnalysisBase/Domains/TorusVectorCalculus.lean:579` and
`Challenges/AnalysisBase/Domains/TorusVectorCalculus.lean:67` have the same
signature and match the note: one jointly C^2 vector field on the open
time-space set, arbitrary t in I and x in R^d, and the full commutator
identity. No periodicity is assumed. The challenge imports Mathlib and
specification definitions only, and its target is listed in
`Challenges/AnalysisBase/Domains/TorusVectorCalculus.json`.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
| --- | --- |
| implicit d : Nat, finite dimension | standing |
| v : real time -> R^d -> R^d | source |
| I : Set real | source |
| hI, I is open | source |
| hv, Function.uncurry v is C^2 on I times R^d | source |
| t : real | source |
| ht, t belongs to I | source |
| x : R^d | source |
| Conclusion: tau : real, argument of the divergence scalar field | typing |
| Conclusion: y : R^d, argument of the divergence scalar field | typing |

There is no project-defined structure, bundle or hypothesis hidden inside
a custom predicate. The custom symbols are the five explicit calculus
definitions and `partialDeriv`, not an assumed commutation property.
`ContDiffOn` is Mathlib's joint C^2 condition on the uncurried map. The
product I times univ is open, so the derivatives involved are ambient
derivatives, not derivatives within a thin subset. All binders are
universal; the result assumes neither existence of a flow nor C^3 regularity.

## Definitions and independent proof sketch

`lean/AnalysisBase/Spec/Domains/TorusVectorCalculus.lean:40` defines divVec
as sum_i partial_i v_i. The Jacobian at `:45` has entry J_ij=partial_j v_i.
`matDeriv` is partial_t plus the directional spatial derivative along v;
`matDerivVec v v` is the componentwise material derivative of v along itself.
These are exact formulas on real Euclidean carriers, with no quotient
section, arbitrary vector choice or hidden dependence. Mathlib's trace is
the sum of diagonal entries (`mathlib/Mathlib/LinearAlgebra/Matrix/Trace.lean:43`).
Thus `(jac v t x * jac v t x).trace` is sum_(i,j) J_ij J_ji, not
trace(J)^2 or the Frobenius square sum_(i,j) J_ij^2.

Write v_i for the coordinate functions and evaluate at (t,x). Expand

    div(D_t v)
      = sum_i partial_i partial_t v_i
        + sum_(i,j) (partial_i v_j)(partial_j v_i)
        + sum_(i,j) v_j partial_i partial_j v_i.

Joint C^2 regularity gives partial_i partial_t v_i = partial_t partial_i v_i
and partial_i partial_j v_i = partial_j partial_i v_i. The first and third
sums therefore combine to D_t(div v). The middle sum is trace(J*J), giving
exactly D_t(div v) = div(D_t v) - trace(J*J). This directly proves the
project lemma in the note's local-time setting and verifies both the sign
and the order of contracted indices.

The outer differentiation of div v is legitimate: div v is C^1 in
space-time. Likewise D_t v is C^1, so its spatial divergence is classical.
The `fderiv` and `deriv` fallbacks never occur here. No integrals, divisions,
representative choices or branch selecting a zero formula appear.

## Vacuity, boundary cases, dependence and target strength

For d=1, I=real and v(t,x)=x^2, div v=2x, D_t(div v)=2x^2,
D_t v=2x^3, div(D_t v)=6x^2 and trace(J*J)=4x^2. The equality is nonzero
at x=1, so the hypotheses do not force triviality.

A diagnostic for the matrix convention is d=2 and v(x)=A x with
A=[[0,-1],[1,0]]. Then div v=0, D_t v=A^2 x=-x,
div(D_t v)=-2, and trace(A^2)=-2. The stated right side is zero.
Replacing the correction by the Frobenius square (which is 2), or by
trace(A)^2 (which is 0), would fail this example. The actual Lean expression
passes it. This is a check of the correct statement, not a counterexample
to it.

At d=0 all spatial sums and the trace vanish, and the identity is 0=0 on
the one-point space. Empty I has no t satisfying ht; the explicit nonempty
examples ensure substantive satisfiability. No boundary point of I is
silently included. The conclusion introduces no constants or witnesses;
it depends only on the given d,v,t,x. There is no nonuniform parameter
hidden in the trace term.

The concrete finite-dimensional target supplies the needed normed-space
properties. No compact-support density claim, L-infinity duality or L-one
weak-compactness claim occurs. The hypotheses have standard mathematical
readings, and the target is the full commutator needed for displacement
calculations, not a special divergence-free or gradient-field case.

## Mechanical checks and conclusion

`mfg.py coherence` emitted no nullary-Prop warning for this target. The
available exported dependency closure was separately checked with the
same nullary-Prop predicate and contains none; its production and challenge
signatures agree. The command failed only because the ledger is outdated,
warned about the claimed task of Torus-Cell-Transport-Rule, and reported
381 upstream declarations lacking notes globally. None is an extra
mathematical premise of this identity. Records were left unchanged; no
fresh compilation or kernel replay is asserted.

Verdict: PASS
The local C^2 assumptions suffice for every mixed derivative, and the
matrix contraction, sign and quantifiers faithfully match the note and
independent calculation. No excess hypothesis or weak replacement target
is present.

Validation: `mfg.py audit-form` accepted this comparison. Only the requested
comparison files were written by this audit; no audit record was submitted.
