# Fidelity comparison: Strongly-Monotone-Derivative-Tangent-Bound

## Premises reconstructed before opening the implementation or challenge

This is an original project lemma, not a transcription of a printed theorem:
the note has `sources: []` and explicitly describes a generalization from a
paper formalization without naming a paper or source locator. No external
source premises can therefore be independently attributed. The local
`literature/` directory is absent; the shared literature directory exists,
but there is no bibliographic citation here to resolve. The specification
below comes from the note's mathematical prose. Reading the note also exposed
its generated primary signature; no implementation or challenge was opened
before recording this reconstruction. This is a limitation of source
independence, not evidence of a printed-source match.

Universally choose a real normed space G, a real-valued function f on G, a
field D of continuous real linear functionals, an arbitrary real c, and a
real-valued Q on G. Assume Q(s w) = s² Q(w) for every real s ≥ 0 and every w.
At every z, D(z) is the actual Fréchet derivative of f. For every ordered
pair z₁,z₂, assume c Q(z₁-z₂) ≤ (D(z₁)-D(z₂))(z₁-z₂).
For every x,y the required conclusion is
f(x) + D(x)(y-x) + (c/2) Q(y-x) ≤ f(y).
Neither positivity of c or Q, continuity of D, nor completeness of G is
assumed. Homogeneity at s = 0 implies Q(0) = 0.

The gradient instance uses a real Hilbert space, an actual gradient at every
point, and Q(w) = ‖w‖². The product instance uses real normed spaces E,F,
a real-valued L on E × F, and an actual derivative at every point. Its lower
bound holds for all pairs in the whole product, with Q(x,a) = ‖a‖²; holding
the first component fixed is expressly insufficient. Its conclusion holds
for every z,w in the product. There are no existential witnesses or freely
chosen constants in any conclusion: the same input c gives exactly c/2.

## Binder and hypothesis classification

Here `source` means the original project specification reconstructed above,
not a claim of support from an unnamed printed source. The tables cover each
target separately and also list variables quantified inside hypotheses.
Universe levels are `typing`. No project-defined structure, bundle, predicate,
or hidden field occurs in these statement types. The upstream linear-map
bundles require additivity and real homogeneity; continuous linear maps also
require continuity, precisely as a Fréchet derivative does.

### `tangent_quad_le_of_strongMonotone`

| Binder or hypothesis | Classification | Mathematical role |
|---|---|---|
| Universe level of G | typing | Lean universe bookkeeping. |
| G : Type* | source | Universally chosen real normed space. |
| [NormedAddCommGroup G] | source | Norm and additive group in the specification. |
| [NormedSpace ℝ G] | source | Real vector space structure compatible with that norm. |
| f : G → ℝ | source | Arbitrary real-valued function. |
| D : G → StrongDual ℝ G | source | Specified field of continuous real linear functionals. |
| c : ℝ | source | Arbitrary real constant, fixed before x,y. |
| Q : G → ℝ | source | Arbitrary specified homogeneous penalty. |
| hQ | source | Degree-two homogeneity for nonnegative scalars. |
| s : ℝ in hQ | source | Every real scalar satisfying the next premise. |
| w : G in hQ | source | Every vector. |
| 0 ≤ s in hQ | source | Nonnegative scaling only. |
| hD | source | D is the derivative everywhere. |
| z : G in hD | source | Every point of G. |
| hmono | source | Global lower bound on the derivative pairing. |
| z₁ : G in hmono | source | Every first point. |
| z₂ : G in hmono | source | Every second point, independently. |
| x : G | source | Every base point in the conclusion. |
| y : G | source | Every endpoint in the conclusion. |

### `tangent_quad_le_of_strongMonotone_snd`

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
| D : E × F → StrongDual ℝ (E × F) | source | Derivative field on the whole product. |
| c : ℝ | source | Same input lower-bound constant. |
| hD | source | Actual Fréchet derivative at every point. |
| z : E × F in hD | source | Every product point. |
| hmono | source | Joint pairing lower bound by the squared second-coordinate distance. |
| z₁ : E × F in hmono | source | Every first product point. |
| z₂ : E × F in hmono | source | Every second product point; no equality of first coordinates. |
| z : E × F | source | Every base point in the conclusion. |
| w : E × F | source | Every endpoint in the conclusion. |

### `tangent_quad_le_of_strongMonotone_gradient`

| Binder or hypothesis | Classification | Mathematical role |
|---|---|---|
| Universe level of E | typing | Lean bookkeeping. |
| E : Type* | source | Arbitrary real Hilbert space. |
| [NormedAddCommGroup E] | source | Underlying normed additive group. |
| [InnerProductSpace ℝ E] | source | Real inner product inducing the norm. |
| [CompleteSpace E] | source | Hilbert completeness, expressly stated in the note. |
| f : E → ℝ | source | Arbitrary real-valued function. |
| gf : E → E | source | Specified gradient field. |
| c : ℝ | source | Same input real constant. |
| hgrad | source | Actual gradient at every point. |
| z : E in hgrad | source | Every point. |
| hmono | source | Gradient pairing bounded below by c times squared distance. |
| z₁ : E in hmono | source | Every first point. |
| z₂ : E in hmono | source | Every second point. |
| x : E | source | Every base point. |
| y : E | source | Every endpoint. |

## Specification, note, Lean and challenge

Verdict: PASS — all three target statements faithfully express the original
project specification. This verdict does not certify correspondence with an
unidentified originating paper.

The implementation targets are at
`lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:65`,
`lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:209`, and
`lean/AnalysisBase/Convex/GradientQuadraticBounds.lean:243`.
Their challenge counterparts are at
`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:23`,
`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:73`, and
`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:100`.
Comparing section variables as well as declaration text gives identical
hypotheses, quantifier scopes and conclusions. The challenge imports only
Mathlib; it does not import the implementation.

The general statement assumes only nonnegative homogeneity, not evenness or
an inner product. The product conclusion uses the second-coordinate norm,
not the norm of the pair. Its hypothesis is over every pair of product
points, just as the note's explicit clarification says. The gradient target
uses a complete real inner product space and `HasGradientAt`, matching the
note's Hilbert setting. There is no extra positivity assumption on c.
All conclusions use the same supplied c with coefficient exactly c/2;
no dimension-dependent or point-dependent constant is introduced.

## Independent mathematical check and permitted generality

Fix w = y-x and set
φ(t) = f(x+t w)-f(x)-t D(x)(w)-(c/2)t²Q(w).
The derivative hypothesis and the chain rule give
φ′(t) = (D(x+t w)-D(x))(w)-ctQ(w).
For t > 0, the lower bound at (x+t w,x) and homogeneity give
ct²Q(w) ≤ t(D(x+t w)-D(x))(w).
Division by the positive t yields φ′(t) ≥ 0. The one-dimensional
mean value theorem, with continuity at both endpoints supplied by actual
differentiability, gives φ(1) ≥ φ(0)=0. This requires neither continuity
of D nor any sign of c or Q. It never divides by t at zero.
Taking Q(v)=‖v.2‖² proves the product statement. Taking Q(v)=‖v‖² and
D(z)(v)=⟪gf(z),v⟫ proves the Hilbert statement.

This proof justifies the normed-space abstraction under the functional
analysis and target-space principles of plan.md section 14: only segment
calculus and a linear pairing are needed. The identified use is the joint
Lagrangian bound stated in the note, with both product and gradient
specializations supplied. No unrecorded generalization of a cited printed
source is being presumed.

## Definitions, vacuity, endpoints and traps

`StrongDual` is exactly the continuous linear dual, as defined in
`.lake/packages/mathlib/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:96`.
`HasFDerivAt` is the genuine little-o derivative predicate
(`.lake/packages/mathlib/Mathlib/Analysis/Calculus/FDeriv/Defs.lean:123`),
and `HasGradientAt` is this predicate for the inner-product functional
(`.lake/packages/mathlib/Mathlib/Analysis/Calculus/Gradient/Basic.lean:68`).
These meanings match the prose. No new definition is audited here; for the
used definitions, the bodies and carriers are appropriate, there is no
quotient-representative issue, and the predicates characterize the claimed
derivatives rather than merely satisfying a one-sided consequence. The
conclusions contain neither an arbitrary `Classical.choose` nor an
unguarded totalized `fderiv` or `gradient`.

For a nontrivial witness take G=ℝ, Q(w)=w², f(x)=(c/2)x² and
D(x)(v)=cxv, for any real c. The monotonicity premise and tangent conclusion
are equalities. The same example is a gradient witness. For the product
case take E=F=ℝ, L(x,a)=(c/2)a² and D(x,a)(h,k)=cak.
For arbitrary normed G and arbitrary allowed Q, c=0 and f=D=0 provide
another witness. These are mathematical witnesses, not newly compiled
Lean witness declarations. The note's squared-norm example should be read
in a Hilbert space with Q=‖·‖², not as a claim that every norm squared is
differentiable or that it works with every Q.

At x=y the conclusion is equality because Q(0)=0. Zero-dimensional spaces
are harmless. Negative c remains valid but does not claim positive strong
convexity. No integral or variable denominator occurs; the sole fixed
denominator is the nonzero real number 2. The product norm need not be an
inner-product norm because only the homogeneity of its second component's
squared norm is used.

The note correctly rejects slice-only monotonicity: for L(x,a)=-x²+a²,
the control derivative is strongly monotone on every x-slice, but with
z=(0,0), w=(1,0) the claimed joint tangent inequality would read 0 ≤ -1.
This is a counterexample to the explicitly excluded interpretation, not
to the actual theorem. Module wording such as “strongly monotone in a
only” must be read with the displayed joint inequality. The result gives
no positive quadratic control in the first coordinate.

There are no support, restricted-measure, L∞-duality, or L¹ weak-compactness
claims here. The scalar target and the gradient's Hilbert structure address
the relevant vector-space trap. These are full tangent-bound project lemmas,
not replacements for an unnamed paper theorem. The prose's TauCeti pointer
is accurate for Q=‖·‖²: see
`.lake/packages/TauCeti/TauCeti/Analysis/Convex/Strong.lean:45`;
it is not a claimed converse for arbitrary Q.

## Mechanical evidence and limits

`mfg.py coherence` and its `--upstream` variant emitted no warning or
problem naming this note, and no zero-argument-Prop warning for its targets.
The statements use no project-defined predicates in their closure.
Coherence as a whole exited 1 with nine unrelated problems: eight
HamiltonJacobi book/note mismatches and an out-of-date `docs/ledger.csv`.
It also reported five task-status warnings for other notes and a global
backlog of 370 upstream declarations without notes. None of the expanded
upstream entries named this note. Those records were not changed.

The existing `.lake/build/lean4mfg/checks.json` reports all three audited
targets passed, within a 10/10 passing challenge with no unproved targets.
This is existing evidence, not a fresh build or kernel replay in this audit.
The proof bodies were inspected and agree with the independent argument.
No other system's comparison was read, and no audit or approval was recorded.

Validation: `mfg.py audit-form` accepted this comparison with verdict PASS.
