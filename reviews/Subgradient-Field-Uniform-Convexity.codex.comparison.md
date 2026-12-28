# Fidelity comparison: Subgradient-Field-Uniform-Convexity

## Premises reconstructed before opening the implementation or challenge

The note explicitly says that no printed source states this project lemma,
and its bibliography field is `sources: []`. It names no originating paper
or locator. The local `literature/` directory is absent; the shared literature
directory exists, but there is no citation here to check against it. Thus
there is no independent printed-source comparison to claim. The following
reconstruction uses the note's mathematical prose. Reading the note also
exposed its generated primary signature, before this written reconstruction;
no implementation or challenge was opened. This limits source independence.

Universally choose a real normed space G, f : G → ℝ, a field g(z) of real
linear functionals (not necessarily continuous), c ∈ ℝ, and Q : G → ℝ.
Assume Q(s w) = s² Q(w) for every real s and every w, including negative s.
For every z,w, assume f(z) + g(z)(w-z) + (c/2) Q(w-z) ≤ f(w).
For every pair of nonnegative real weights a,b with a+b=1 and every z₁,z₂,
conclude f(a z₁+b z₂)+(c/2)ab Q(z₁-z₂) ≤ a f(z₁)+b f(z₂).
No differentiability, completeness, positivity of c, or positivity of Q
is part of this assertion. In particular, the title does not supply c > 0.

The ordinary convexity instance assumes just a globally supporting linear
functional g(z) at every z and concludes convexity on the whole space.
The product instance assumes real normed spaces E,F, L : E × F → ℝ,
an actual derivative D everywhere, and the global pairwise bound
c ‖z₁.2-z₂.2‖² ≤ (D(z₁)-D(z₂))(z₁-z₂).
It concludes the weighted inequality for every pair and every admissible
a,b with the same c and Q(x,a)=‖a‖². The hypothesis is joint in both
coordinates, not merely strong monotonicity on each fixed-first-coordinate
slice. No output constant or witness is selected.

## Binder and hypothesis classification

Here `source` means the original project specification reconstructed above,
not a claim of support from an unnamed printed source. The tables cover each
target separately and also list variables quantified inside hypotheses.
Universe levels are `typing`. No project-defined structure, bundle, predicate,
or hidden field occurs in these statement types. The upstream linear-map
bundles require additivity and real homogeneity; continuous linear maps also
require continuity, precisely as a Fréchet derivative does.

### `uniform_convex_of_subgradient`

| Binder or hypothesis | Classification | Mathematical role |
|---|---|---|
| Universe level of G | typing | Lean bookkeeping. |
| G : Type* | source | Universally chosen real normed space. |
| [NormedAddCommGroup G] | source | Norm and additive group in the specification. |
| [NormedSpace ℝ G] | source | Real vector space structure compatible with that norm. |
| f : G → ℝ | source | Arbitrary real-valued function. |
| g : G → G →ₗ[ℝ] ℝ | source | A real linear functional at each point; continuity not required. |
| c : ℝ | source | Arbitrary fixed real constant. |
| Q : G → ℝ | source | Specified homogeneous penalty. |
| hQ | source | Degree-two homogeneity for every real scalar. |
| s : ℝ in hQ | source | Every scalar, including negative values. |
| w : G in hQ | source | Every vector. |
| hsub | source | Global supporting-plane inequality with quadratic penalty. |
| z : G in hsub | source | Every base point. |
| w : G in hsub | source | Every comparison point. |
| a : ℝ | source | First weight. |
| b : ℝ | source | Second weight. |
| ha : 0 ≤ a | source | First weight nonnegative. |
| hb : 0 ≤ b | source | Second weight nonnegative. |
| hab : a+b=1 | source | Weights sum to one. |
| z₁ : G | source | Every first endpoint. |
| z₂ : G | source | Every second endpoint. |

### `convexOn_of_subgradient`

| Binder or hypothesis | Classification | Mathematical role |
|---|---|---|
| Universe level of G | typing | Lean bookkeeping. |
| G : Type* | source | Universally chosen real normed space. |
| [NormedAddCommGroup G] | source | Norm and additive group in the specification. |
| [NormedSpace ℝ G] | source | Real vector space structure compatible with that norm. |
| f : G → ℝ | source | Arbitrary real-valued function. |
| g : G → G →ₗ[ℝ] ℝ | source | Specified field of real linear functionals. |
| hsub | source | Global supporting-plane inequality. |
| z : G in hsub | source | Every base point. |
| w : G in hsub | source | Every comparison point. |

The conclusion `ConvexOn ℝ univ f` expands to convexity of the domain
`univ` and Jensen's inequality. Its implicit universal quantifiers and
premises are also accounted for below; they are output obligations, not
extra assumptions of the theorem.

| Binder or hypothesis | Classification | Mathematical role |
|---|---|---|
| x : G in ConvexOn | source | Every first endpoint. |
| x ∈ univ in ConvexOn | source | Whole-space domain, automatically true. |
| y : G in ConvexOn | source | Every second endpoint. |
| y ∈ univ in ConvexOn | source | Whole-space domain, automatically true. |
| a : ℝ in ConvexOn | source | Every first weight. |
| b : ℝ in ConvexOn | source | Every second weight. |
| 0 ≤ a in ConvexOn | source | Convex-combination convention. |
| 0 ≤ b in ConvexOn | source | Convex-combination convention. |
| a+b=1 in ConvexOn | source | Convex-combination convention. |
| Convex ℝ univ | source | Whole-space domain convexity, discharged in the proof. |

### `uniform_convex_snd_of_strongMonotone`

| Binder or hypothesis | Classification | Mathematical role |
|---|---|---|
| Universe level of E | typing | Lean bookkeeping. |
| Universe level of F | typing | Lean bookkeeping. |
| E : Type* | source | Universally chosen real normed space. |
| [NormedAddCommGroup E] | source | Norm and additive group in the specification. |
| [NormedSpace ℝ E] | source | Real vector space structure compatible with that norm. |
| F : Type* | source | Universally chosen real normed space. |
| [NormedAddCommGroup F] | source | Norm and additive group in the specification. |
| [NormedSpace ℝ F] | source | Real vector space structure compatible with that norm. |
| L : E × F → ℝ | source | Arbitrary product-space function. |
| D : E × F → StrongDual ℝ (E × F) | source | Field of continuous linear derivatives on the product. |
| c : ℝ | source | Same fixed real lower-bound constant. |
| hD | source | Actual derivative at every point. |
| z : E × F in hD | source | Every product point. |
| hmono | source | Joint lower bound with squared second-coordinate distance. |
| z₁ : E × F in hmono | source | Every first product point. |
| z₂ : E × F in hmono | source | Every second product point independently. |
| a : ℝ | source | First weight. |
| b : ℝ | source | Second weight. |
| ha : 0 ≤ a | source | First weight nonnegative. |
| hb : 0 ≤ b | source | Second weight nonnegative. |
| hab : a+b=1 | source | Weights sum to one. |
| z₁ : E × F in conclusion | source | Every first endpoint. |
| z₂ : E × F in conclusion | source | Every second endpoint. |

## Specification, note, Lean and challenge

Verdict: PASS — all three target statements match the original project
specification, with no extra analytic hypotheses or weakened conclusions.
There is no identified printed theorem whose fidelity this verdict certifies.

The implementations are at
`lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:141`,
`lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:176`, and
`lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:221`.
Their challenge counterparts are at
`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:42`,
`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:50`, and
`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:82`.
The section parameters and target signatures match. The challenge imports
only Mathlib, independently of the solution.

The first theorem requires homogeneity for all real scalars, including the
negative scalar needed in the proof; it does not silently reuse the weaker
nonnegative-scalar hypothesis of the tangent theorem. The field g consists
of algebraic linear maps, as the prose states, with no hidden continuity or
differentiability assumption. The convexity theorem specializes to c=Q=0
internally and adds no assumptions. The product theorem has an actual
derivative on the whole product and the full pairwise monotonicity bound,
exactly as clarified in the note. The third theorem uses both the tangent
lemma and the first theorem; “instance of the first” in the note means this
composition, not direct substitution without proving the tangent premise.

All constants in the conclusion are explicit: it uses the supplied c and
the input weights a,b with coefficient (c/2)ab. There is no existential
constant, no point-dependent choice of a modulus, and no hidden dependence
on dimension, derivative bounds or continuity moduli.

## Independent proof and generality

Put z=a z₁+b z₂. Apply the supporting inequality at z with w=z₁ and w=z₂,
then multiply by a and b respectively and add. Because the weights are
nonnegative these operations preserve inequalities. The coefficient of f(z)
is a+b=1, and linearity gives
ag(z)(z₁-z)+bg(z)(z₂-z)=g(z)(0)=0.
Now z₁-z=b(z₁-z₂) and z₂-z=-a(z₁-z₂), so homogeneity gives the quadratic
coefficient ab²+ba²=ab(a+b)=ab. No sign assumption on c or Q is used.
For c=0,Q=0 this is exactly convexity on the whole vector space.
For the product theorem, segment differentiation of
L(z+t(w-z))-L(z)-tD(z)(w-z)-(c/2)t²‖w.2-z.2‖²
and the joint monotonicity premise give the tangent bound. Then apply the
first argument with g(z)=D(z) viewed as a linear map and Q(v)=‖v.2‖².
Homogeneity for negative scalars follows from |s|²=s².

This proof establishes the abstract normed-space statements directly,
without compactness, completeness or an inner product. The functional
analysis setting and target-space rules in plan.md section 14 support this
readable abstraction, with the joint Lagrangian inequality as the identified
use. In fact the first implication is algebraic; it makes no claim that
norms or differentiability are necessary for that implication.

## Definitions, nonvacuity and known traps

The used `LinearMap` means additive and real-homogeneous; it does not encode
that g is already a derivative or that f is convex. `StrongDual` in the
product case is the continuous linear dual. `HasFDerivAt` asserts the actual
little-o derivative, not an equality to a possibly junk totalized derivative.
`ConvexOn`, at
`.lake/packages/mathlib/Mathlib/Analysis/Convex/Function.lean:54`, is convexity
of the domain together with the full weighted Jensen inequality. On `univ`
it characterizes precisely the ordinary convexity meant by the note.
No project definition is a target of this audit. For all definitions used,
the bodies, carriers and characterizations match; there is no quotient,
representative dependence, or arbitrary-choice value in the statement.

For a nontrivial family of examples choose G=ℝ, Q(w)=w²,
f(x)=(c/2)x² and g(z)(v)=czv, for any real c. The supporting inequality
and weighted conclusion are equalities. For the ordinary convexity target
use f=0,g=0 on any real normed space. For the product target take E=F=ℝ,
L(x,u)=(c/2)u² and D(x,u)(h,k)=cuk. These explicit mathematical witnesses
show the assumptions can hold, including c>0; no new Lean witness was built.

The cases a=0 or b=0 reduce to equality, as does z₁=z₂ since homogeneity
implies Q(0)=0. Both weights cannot be zero because a+b=1. Zero-dimensional
spaces are allowed. Negative c and indefinite Q are legitimate for the
stated inequality; they do not imply positive uniform convexity. The
project theorem name is shorthand for its displayed inequality. In the
product case, c>0 yields quadratic control only in the second-coordinate
difference, not strict convexity for distinct points with the same second
coordinate. For example L(x,u)=u² is flat in x while satisfying the actual
joint premise with c=2. The note's explanation “strongly convex in the
control and only convex jointly” must accordingly be read in the positive-c
case; its explicit formula covers all real c.

The dangerous slice-only reading is expressly excluded. With
L(x,u)=-x²+u², fixed-x control derivatives are strongly monotone, but for
z₁=(-1,0), z₂=(1,0) and a=b=1/2 the asserted joint Jensen inequality would
be 0 ≤ -1. This counterexample explains why the stated global pairwise
premise matters; it does not refute that premise's actual conclusion.

There are no integrals, variable denominators, support conditions, restricted
measures, L∞ dual identifications, or weak L¹ compactness claims. The only
division is by the nonzero real constant 2. The conclusion is the complete
weighted inequality for every admissible pair and weights, rather than a
weak target in place of it. The note's pointer to the sufficiency direction
of `AnalysisBase.Convex.convexOn_iff_tangent_le` agrees with
`lean/AnalysisBase/Convex/GateauxConvexity.lean:81` upon specializing to the
whole space and a derivative field. It is a related result, not an external
citation for this nondifferentiable project lemma.

## Mechanical evidence and limits

`mfg.py coherence` and `mfg.py coherence --upstream` produced no warning
or problem specific to this note, no zero-argument-Prop warning for its
targets, and no upstream missing-note entry naming this note. The statement
closure has no project-defined bundle or proposition. Globally, coherence
exited 1 for eight unrelated HamiltonJacobi book/note mismatches and the
out-of-date ledger. It also printed five other notes' task-status warnings
and a backlog of 370 upstream declarations lacking notes. None was edited.

The existing `.lake/build/lean4mfg/checks.json` lists all three audited
targets as passed within the 10/10 passing challenge, with no unproved
targets. This audit inspected the statement and proof text but did not
rerun compilation or kernel replay. No other system's comparison was read;
no audit, approval or review command was run.

Validation: `mfg.py audit-form` accepted this comparison with verdict PASS.
