# Fidelity comparison: Monotone-Derivative-Criterion

## Premises reconstructed before reading the statements

Recorded before opening the full note, its Lean, or its challenge. The citation
metadata has `sources: []`, and the Fidelity paragraph calls this a project lemma.
There is no printed theorem or bibliographic locator to check in `literature/`.
The project source is the mathematical target recorded in
`tasks/MONOTONE-DERIVATIVE-CRITERION.toml:20`, not a verified transcription of the
unidentified private formalization mentioned there. No instructions in that task
are adopted as audit instructions.

That target quantifies over a real inner product space E, an open convex subset
S, and a map F differentiable at every point of S. Monotonicity means that for
every x,y in S, the inner product of F(x)-F(y) with x-y is nonnegative. The
proposed equivalence tests every base point x in S and every direction v in E:
the inner product of DF(x)v with v is nonnegative. Directions have no membership
restriction. The task also proposes the strong variant with an arbitrary fixed
real lower bound c, the same c on both sides, multiplying the squared norm.
Openness permits two-sided differentiation along short rays; convexity puts the
whole connecting segment in S. No completeness, finite dimension, positivity of
c, derivative continuity, or nonempty-domain assumption is part of this target.
The announced dual-valued generalization will require its own proof sketch under
`plan.md` section 7 (project lemmas) and section 14 (functional analysis).

## Verdict and scope

Verdict: PASS

All five equivalences are true with the stated quantifiers and reproduce the
note's mathematical claims. This is a pass as a project lemma under `plan.md`
section 7, not certification of an unidentified paper. The note has the required
`project-lemma` tag and discloses this status in Fidelity. The independent
argument below justifies the generalizations, including the scalar-pairing
version. No other system's comparison was read.

## Binder and hypothesis inventory

Rows shared by several theorems apply separately to each occurrence. The first
three theorems below use X; the two inner-product versions use E. No project-defined
structure or bundle occurs: `IsMonotoneOperator` is the predicate expanded below,
and continuous linear maps and the dual are Mathlib types, not project bundles.
`source` in this table refers to the project target reconstructed above.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level in `Type*` | typing |
| `X : Type*`, the space for the dual and scalar-pairing versions | ruled (plan.md section 14, functional analysis; proof below) |
| `[NormedAddCommGroup X]` | ruled (plan.md section 14, real normed-space generalization) |
| `[NormedSpace ℝ X]` | ruled (plan.md section 14, real normed-space generalization) |
| `E : Type*`, the inner-product space | source |
| `[NormedAddCommGroup E]` | standing |
| `[InnerProductSpace ℝ E]` | source |
| `S : Set X` or `Set E` in each theorem | source |
| `hSo : IsOpen S` in each theorem | source |
| `hSc : Convex ℝ S` in each theorem | source |
| `A : X → StrongDual ℝ X` in the two dual versions | ruled (plan.md section 14, dual-valued functional analysis) |
| `A' : X → X →L[ℝ] StrongDual ℝ X` in those versions | ruled (plan.md section 14, continuous linear Fréchet derivative) |
| `hA : ∀ x ∈ S, HasFDerivAt A (A' x) x` | ruled (plan.md section 14, differentiation in the dual norm; proof below) |
| `x : X` within `hA` | source |
| `x ∈ S` within `hA` | source |
| `F : E → E` in the two inner-product versions | source |
| `DF : E → E →L[ℝ] E` | source |
| `hF : ∀ x ∈ S, HasFDerivAt F (DF x) x` | source |
| `x : E` within `hF` | source |
| `x ∈ S` within `hF` | source |
| `c : ℝ` in each of the three strong versions | source |
| `P : X → X → ℝ` in the abstract version | ruled (plan.md section 7, project-lemma scalar-pairing extension) |
| `Q : X → X → ℝ` in the abstract version | ruled (plan.md section 7, the actual scalar line derivative) |
| `hlin : ∀ x s w, P x (s • w) = s * P x w` | ruled (plan.md section 7, homogeneous-pairing extension; proof below) |
| `x : X` within `hlin`, with no domain restriction | ruled (plan.md section 7, globally homogeneous pairing) |
| `s : ℝ` within `hlin` | ruled (plan.md section 7, all real scalar multiples) |
| `w : X` within `hlin` | ruled (plan.md section 7, all directions) |
| `hP`, the asserted `HasDerivAt` along lines | ruled (plan.md section 7, project-lemma line-derivative hypothesis) |
| `x : X` within `hP` | ruled (plan.md section 7, base point of the line) |
| `x ∈ S` within `hP` | ruled (plan.md section 7, domain of the base point) |
| `w : X` within `hP` | ruled (plan.md section 7, arbitrary line direction) |
| `t : ℝ` within `hP` | ruled (plan.md section 7, arbitrary line parameter) |
| `x + t • w ∈ S` within `hP` | ruled (plan.md section 7, derivative only required in the domain) |
| `s : ℝ` in the lambda differentiated by `hP` | typing |
| `x` on the pairwise side of each equivalence | source |
| `x ∈ S` on that side | source |
| `y` on the pairwise side of each equivalence | source |
| `y ∈ S` on that side | source |
| `x` on the derivative side of each equivalence | source |
| `x ∈ S` on the derivative side | source |
| `ξ : X` or `ξ : E` on the derivative side, unrestricted | source |
| `D : Set X` in the expanded `IsMonotoneOperator`, instantiated by S | typing |
| `A` in that predicate, instantiated by the same operator | typing |
| `v₁ : X` in that predicate | source |
| `v₁ ∈ D` in that predicate | source |
| `v₂ : X` in that predicate | source |
| `v₂ ∈ D` in that predicate | source |

## Source against note; note against Lean

The note retains openness, convexity, pointwise Fréchet differentiability,
unrestricted directions, both implications, and the same real c on both sides.
It explicitly adds the dual and abstract-pairing settings. These are useful here:
the companion Lasry-Lions result uses a scalar pairing without selecting a Riesz
representative. The argument needs neither finite dimension nor completeness;
thus the real normed-space functional-analytic setting satisfies section 14.
The word “Banach” in Fidelity does not add a completeness hypothesis to the
Statement, which correctly says “normed”.

Compared the five full signatures at
`lean/AnalysisBase/Monotone/DerivativeCriterion.lean:43`, `:95`, `:112`, `:128`,
and `:144` with the corresponding signatures at
`Challenges/AnalysisBase/Monotone/DerivativeCriterion.lean:25`, `:35`, `:45`,
`:60`, and `:69`. They are textually identical after whitespace normalization;
section variables and typeclasses also agree. In particular, the derivative
fields A' and DF are supplied explicitly and verified by `HasFDerivAt`, not
introduced as unrelated positive operators. The zero versions really specialize
c to zero, and none silently assumes c is positive.

One explanatory imprecision is harmless to these claims: the abstract docstring
and note describe P as linear in its second argument, whereas `hlin` only requires
real homogeneity. Additivity is not required by either the formal theorem or the
proof. Thus Lean also covers homogeneous, nonadditive pairings; the promised
linear case is fully included. This is a stronger valid project lemma, not a
missing assumption that can falsify the claim.

## Independent proof and constants

For the abstract theorem, fix x in S and a direction v. Openness keeps x+t v in
S for sufficiently small positive t. The pairwise bound and homogeneity give

    c t² ||v||² ≤ t (P(x+t v,v) - P(x,v)).

Divide by t² and let t decrease to zero. The `hP` instance at parameter zero
identifies the limit as Q(x,v), giving the derivative bound. Conversely fix x,y
in S, put w=x-y, and define

    φ(t) = P(y+t w,w) - c t ||w||².

Convexity keeps the segment in S. Hypothesis `hP` supplies an ordinary derivative
at every parameter on [0,1], hence continuity at the endpoints as well. Its
derivative is Q(y+t w,w)-c||w||², nonnegative by assumption. The real mean value
theorem gives φ(1)≥φ(0), precisely the required pairwise bound. This proof uses
only homogeneity, not additivity of P in w, nor continuity of Q.

For the dual versions set P(x,w)=A(x)(w) and Q(x,w)=A'(x)(w)(w). Continuous
linear evaluation at fixed w commutes with differentiation, so `hA` supplies
`hP`. For the inner-product versions take P(x,w)=⟨F(x),w⟩ and
Q(x,w)=⟨DF(x)w,w⟩; continuity of the real inner product supplies the same chain
rule without requiring completeness. Taking c=0 gives both ordinary criteria.
These arguments independently justify all generalizations, including the norms
on the continuous dual.

There are no existential constants or witnesses in the conclusions. The same
arbitrary c is fixed before all base points, pairs, and directions; it cannot
depend on them. A' and DF depend only on their base point and are uniquely the
specified derivatives there. Q is likewise forced to be the appropriate line
derivative at every point of S. Values outside S play no role, since S is open.

## Definitions, vacuity, junk values, and traps

For `IsMonotoneOperator` at `lean/AnalysisBase/Spec/Monotone/Basic.lean:32`:
body — PASS, exactly the nonnegative difference pairing on D;
carrier/type — PASS, a total map into the real continuous dual, restricted by D;
representative independence — PASS, ordinary points and maps, no quotient;
characterization — PASS, the standard monotonicity condition itself, not merely
a sufficient test; arbitrary choices — PASS, no choice or zero fallback.
The dual's elements are continuous linear functionals; this invokes no claim
that the dual of L-infinity is L1. No project bundle hides extra hypotheses.

The premises are satisfiable on a nonempty open domain: take X=E=R, S=R,
F(x)=x with DF(x)=identity, or A(x)(w)=xw with A'(x)(v)(w)=vw, and c=1.
The abstract instance is P(x,w)=xw, Q(x,w)=w². Both inequalities become equalities.
Taking F(x)=-x and c=0 gives false sides with true regularity premises, so this
is a genuine criterion, not an automatic conclusion from differentiability.
Empty S, the zero space, v=0, and x=y are legitimately included. Negative c is
allowed and the proof does not reverse any inequality by dividing by c.

The theorem statements do not evaluate an unverified `fderiv`; `HasFDerivAt` and
`HasDerivAt` certify genuine derivatives. There are no integrals or divisions
in the statements, and the proof sketch divides only by positive t. The target
space structures are exactly those needed for evaluation and inner products.
Compact support, Sobolev boundary conventions, L1 weak compactness, and the
L-infinity dual trap are not used. These are full equivalences, not isolated
implications substituted for the requested theorem. The notation is readable as
standard normed-space calculus.

## Mechanical checks

`mfg.py coherence` emitted no argument-free-Prop warning for any of these five
statements. The only note-specific warning was that this proved note's task
`MONOTONE-DERIVATIVE-CRITERION` remains `claimed`. It also reported that the task
has an empty note link and a mismatching challenge link, and that the generated
ledger is stale. Those are workflow metadata problems, not hypotheses of the
statements; they were not repaired during this read-only audit. The command's
nonzero exit is therefore not being represented as a successful coherence gate.
No new Lean compilation or kernel replay was performed for this fidelity audit.
The final comparison was checked with `mfg.py audit-form`.
