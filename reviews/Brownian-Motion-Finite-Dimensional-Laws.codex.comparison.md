# Fidelity comparison (codex)

## Source premises reconstructed before opening Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, bibliography key
`MR2001996` (sixth edition; the local PDF carries the later Springer printing).
Only citation metadata, including its summaries, was inspected before the source;
no note Statement, Lean implementation, challenge, or other auditor comparison
was read before this reconstruction was written.

Standing conventions: Chapter 2, pp. 8–11, uses Borel sigma-algebras on finite
Euclidean spaces, measurable coordinate random variables, and probability
measures of total mass one. It declares probability spaces complete on p. 8.
Finite-dimensional distributions concern all Borel rectangles, not just smooth
test functions. No smoothness or moment hypothesis may be silently substituted
for the theorem being asserted.

Equation (2.2.2), p. 12: fix n and x and a Brownian process under P^x.
For every finite nondecreasing list 0≤t₁≤⋯≤t_k and all Borel sets F_i ⊆ ℝⁿ,
the rectangle probability is the successive-kernel integral with initial point
x and successive densities p(t₁,x,x₁), p(t₂−t₁,x₁,x₂), … . The source explicitly
interprets p(0,x,y)dy as δ_x(dy), not an ordinary Lebesgue density. For
0<t₁<⋯<t_k this is the usual product Lebesgue integral of the heat kernels.
No path-continuity assumption is used in this distributional identity. There
are no existential constants; the value depends on x, times, sets and dimension.
The zero-time and repeated-time endpoint cases exist as measure kernels and
must not be claimed as Lebesgue-density formulas.

## Source against note and note against Lean

Verdict: PASS — this is the explicitly disclosed strictly-positive-gap density
case of (2.2.2), with correct endpoints, indexing and initial point. The omitted
zero-gap cases require Dirac kernels rather than this density expression.

Compared `vault/AnalysisBase/Stochastic/Brownian-Motion-Finite-Dimensional-Laws.md`
with `Challenges/AnalysisBase/Stochastic/BrownianMotionTransition.lean:44`.
The Statement explicitly assumes 0=t₀<t₁<⋯<t_k. Its Fidelity section says the
source allows ties and time zero, explains the singular measure convention,
and does not claim those cases have been formalized. This meets plan.md
section 7's disclosed-restricted-statement rule. The endpoint exclusion has a
mathematical reason, as required by section 14: a point mass in positive
dimension is not absolutely continuous with respect to Lebesgue measure.

The j-th factor is p(t_{j+1}−t_j, x_j, x_{j+1}), where `Fin.cons x y`
puts x before the integration variables. For j=0 the previous location is
exactly x, not y₀ or the random value B₀. The time difference is real subtraction,
and `StrictMono t` makes it positive. `Set.univ.pi F` restricts every integration
coordinate, and the event uses `t j.succ`, so neither the time-zero slot nor
the final observation is lost. For k=2 the expression is explicitly
p(t₁,x,y₁)p(t₂−t₁,y₁,y₂), as required.

## Binder table

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| Universe of Ω | typing | Set-size bookkeeping. |
| `Ω : Type*` | source | Underlying sample space. |
| `[MeasurableSpace Ω]` | typing | Specifies its sigma-algebra; completion convention addressed below. |
| `n : ℕ` | source | Finite spatial dimension, including the consistent zero-dimensional case. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | Process at all nonnegative times. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Deterministic initial point. |
| `P : Measure Ω` | source | The measure playing the role of P^x; normalization follows from hB. |
| `hB : IsPreBrownianMotion B x P` | source | Brownian finite-dimensional laws in coordinate form, (2.2.15). |
| `hB.isPreBrownianReal_coord` | source | Each coordinate after subtracting x is real pre-Brownian. |
| `i : Fin n` in that field | source | Each spatial coordinate. |
| Scalar `.hasLaw` inside that field | source | All scalar finite-dimensional Brownian laws. |
| `I : Finset ℝ≥0` in `.hasLaw` | source | Every finite time set. |
| Nested `HasLaw.aemeasurable` | ruled (plan.md section 14, general measure spaces) | AE-measurable law formulation on uncompleted spaces; the completion and representative proof is below. |
| Nested `HasLaw.map_eq` | source | Exact centered Gaussian marginal with covariance min(s,t). |
| `hB.iIndepFun_coord` | source | Independence of entire coordinate paths, not just fixed-time pairs. |
| `k : ℕ` | source | Number of observations. |
| `t : Fin (k+1) → ℝ≥0` | typing | The observation list with a prepended time-zero slot. |
| `ht : StrictMono t` | ruled (plan.md section 7, disclosed restricted statements; section 14, endpoint reason) | Positive-gap density case; the note explicitly explains excluded Dirac cases. |
| `ht0 : t 0 = 0` | source | Fixes the initial slot at the source's initial time. |
| `F : Fin k → Set ℝⁿ` | source | Arbitrary observation sets. |
| `hF : ∀ j, MeasurableSet (F j)` | standing | The source's Borel sets. |
| `j : Fin k` in `hF` | source | Every observation set is Borel. |
| Event variable `ω : Ω` | typing | Sample-space argument. |
| `j : Fin k` in the event | source | Simultaneous membership at every observation. |
| Integration variable `y : Fin k → ℝⁿ` | source | All k spatial observation variables. |
| Product variable `j : Fin k` | source | One transition factor for each successive increment. |
| Inferred `volume` on `(Fin k → ℝⁿ)` | standing | Product Lebesgue measure dx₁⋯dx_k. |

## Meaning of the Brownian hypotheses

Inspected `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39` and the
upstream `IsPreBrownianReal` and `HasLaw` definitions in
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75` and
`.lake/packages/mathlib/Mathlib/Probability/HasLaw.lean:39`.
The two local fields are the centered real Brownian finite-dimensional laws of
each coordinate, and independence of the whole coordinate paths with their
product sigma-algebras. Independence of whole paths is not independence at
only one time. It follows from finite cylinder independence by the pi-lambda
argument; conversely it gives the independence of all finite coordinate blocks.
Together these fields give exactly the vector finite-dimensional Brownian laws.

The real predicate requires `HasLaw` for every finite time set, hence both
AEMeasurability and equality of pushforward measures with centered Gaussian laws
of covariance min(s,t). On a complete source probability space this supplies
measurable versions (indeed AE-measurable Euclidean maps are measurable there).
On an uncompleted space the law assertions use AE-measurable maps: for any
finite list choose measurable representatives simultaneously, prove the law
formula for them, and transfer through equality outside a measurable null set.
This proves the extension to general measure spaces allowed by plan.md section
14. The statements do not mistakenly assert that every evaluation is everywhere
measurable on an arbitrary uncompleted space. For events, outer-measure
values of AE-equal preimages coincide; for maps, Mathlib's AEMeasurable
pushforward lemmas apply. These are legitimate law statements, not use of
`Measure.map`'s nonmeasurable fallback.

Definition assessment of `IsPreBrownianMotion`:

- Body: PASS. The two fields give independent real Brownian coordinates after
  subtracting x, including their full finite-dimensional laws.
- Carrier/type: PASS. Finite-dimensional real Euclidean values, nonnegative
  times, arbitrary measurable Ω and measure P; no missing vector-space
  regularity is being inferred for an infinite-dimensional target.
- Independence of representatives: PASS. B is an actual process; the finite
  laws are unchanged under timewise AE equality. Any measurable event in the
  path product depends on countably many evaluations, so such changes preserve
  the coordinate-path independence as well. No uncountable intersection of
  probability-one events is assumed.
- Characterization: PASS for the stated law predicate, with the completion
  convention just described. Independent scalar centered Gaussian blocks imply
  covariance min(s,t)I and the heat-kernel laws; conversely these laws imply
  the scalar laws and independence of coordinate cylinder events, hence paths.
  Continuity is deliberately not included in the pre-Brownian notion.
- Arbitrary choices: PASS. The predicate contains no `Classical.choose` or
  chosen value off a good set. Upstream Gaussian measures are fixed by their
  laws. Their covariance matrices are positive semidefinite: min(s,t) is the
  Gram matrix of interval indicators, so the Gaussian square-root fallback is
  never used.

In particular P is a probability measure even when n=0: `iIndepFun_coord`
applied to the empty finite subfamily says P(univ)=1. This is also the content
of Mathlib's `iIndepFun.isProbabilityMeasure` in
`.lake/packages/mathlib/Mathlib/Probability/Independence/Basic.lean:789`.
The zero measure cannot make the target vacuous. For n>0 the scalar laws also
force normalization. Constant paths in dimension zero give an explicit
satisfiable boundary case; canonical Wiener processes give nontrivial examples
in every positive dimension and at every starting point.

## Transition-density definition checks

Inspected `lean/AnalysisBase/Spec/Stochastic/TransitionDensity.lean:30`.
Body: PASS on the stated domain. It is
`(2 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t))`,
with the negative real exponent, Euclidean squared norm and factor 2t exactly
as printed on p. 12. Carrier/type: PASS, a real-valued function on finite
Euclidean space, with Borel measurability and Lebesgue measure. Representative
independence: PASS, since points and norms have no quotient ambiguity.
Characterization: PASS for t>0: factorizing the exponential and the power gives
the product of n independent N(x_i,t) densities. Choice dependence: PASS,
there is no arbitrary `Classical.choose`; t≤0 is explicitly outside its density
interpretation and none of these claims evaluates it there. At t=0 and n≥1
the total Lean expression is zero, not a Dirac density. For n=0 it is the
constant one on the one-point space. Neither case is silently used to model a
singular positive-dimensional law.

For positive t the density is finite, strictly positive, Borel measurable and
has integral one by multiplying the one-dimensional Gaussian integrals.
Therefore `ENNReal.ofReal` removes no negative part and the lower integral
agrees with the nonnegative classical integral. Finiteness is established by
the normalization/law identity, rather than assumed by replacing a divergent
Bochner integral with zero. Lebesgue measure on `EuclideanSpace ℝ (Fin n)` is
the product coordinate Lebesgue measure, and volume on a finite function space
of these vectors is the corresponding product volume.

## Independent proof, endpoints, and weak-target checks

For strict times the successive vector increments are independent and have
normal laws N(0,(t_{j+1}−t_j)I). Their joint law therefore has the product
of the centered transition densities. The affine triangular map
(z₁,…,z_k) ↦ (x+z₁,…,x+z₁+⋯+z_k) has determinant one and preserves Lebesgue
measure. Its inverse takes successive differences, giving exactly the target
product of kernels. B₀=x almost surely supplies the initial point.
The argument uses only finite-dimensional laws and independence; it also
justifies dropping path continuity and the complete-space convention as a
measure-theoretic generalization under plan.md section 14. There is no
existential constant, witness or exceptional choice in the conclusion; its
value is determined by B,P,x,n,k,t,F.

Boundary checks: for k=0 the event is Ω and the integral is one over the
one-point empty product. The Brownian bundle forces P(Ω)=1 even when n=0.
If any F_j is empty both sides are zero; if all are whole space both sides
are one. In dimension zero each spatial factor is a singleton with mass one,
and the statement still reduces to the correct membership event.

For the excluded endpoints the source convention can be recovered in prose:
merge equal consecutive times and intersect their Borel sets; a time-zero
observation contributes the indicator of x∈F. This is not a proof of an
ordinary-density statement at those endpoints. Indeed for n=1, t₁=0 and
F₁=ℝ, the latter would give 1 on the left and 0 on the right, since the total
Lean density at zero is zero. That counterexample verifies why the restriction
is necessary for this expression, rather than disguising a lost valid endpoint.

Vacuity is excluded by canonical Wiener processes in positive dimensions and
strict lists t_j=j. No target is merely a normalization lemma substituted for
(2.2.2): all joint Borel rectangles at any finite strictly positive time list
are present. Full kernel coverage including ties is not certified by this PASS.
Readability is standard after translating the Fin indices. There is no use of
fderiv, compact-support notation, L-infinity duality or an L-one compactness
claim. Vector regularity and integration conventions are explicit above.

## Mechanical check and scope

`mfg.py coherence` completed against the current export: 1798 notes, two
problems, both unrelated stale built book editions. It printed no warning for
this note and no zero-argument `Prop` warning. The inspected local specification
closure contains parameterized Brownian predicates, not an assumed fixed
proposition concealing the theorem.

The requested declarations are challenge targets with `sorry`; their solution
modules under `lean/AnalysisBase/Stochastic/` are absent in this checkout.
This PASS is a statement-fidelity verdict, not checked proof evidence. The
note's generated status says stated / queued; its prose descriptions of proofs
are not accepted as evidence that those proofs are present here. No other
auditor's comparison or seeded-test fixture was read.
