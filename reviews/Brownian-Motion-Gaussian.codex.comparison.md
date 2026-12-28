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

Section 2.2, p. 13, (2.2.3)–(2.2.7): for every n, x and Brownian
process started at x, every finite collection 0≤t₁≤⋯≤t_k has a multivariate
normal joint law. For every real test vector u its characteristic function is
exp(−uᵀCu/2+i uᵀM), with M=(x,…,x) and block covariance
C_ab=min(t_a,t_b)I_n. Thus for every s,t≥0 and coordinate pair i,j the
covariance is min(s,t)δ_ij. Repeated times, time zero and singular covariance
matrices are allowed. Arbitrary ordering of finite collections follows by
permuting coordinates. These are law and second-moment statements; they do not
need continuity. The mean and covariance are explicitly determined by x,n and
the observation times, not additional existential data or arbitrary choices.

## Source against note and note against Lean

Verdict: PASS — the three conclusions give joint Gaussianity, every coordinate
covariance, and the exact joint normal law, including arbitrary and repeated
times. The specified covariance is genuinely positive semidefinite.

Compared `vault/AnalysisBase/Stochastic/Brownian-Motion-Gaussian.md` with
`Challenges/AnalysisBase/Stochastic/BrownianMotionGaussian.lean:29`,
`Challenges/AnalysisBase/Stochastic/BrownianMotionGaussian.lean:38` and
`Challenges/AnalysisBase/Stochastic/BrownianMotionGaussian.lean:47`.
The source's block entry t_min(a,b)I for ordered times is precisely
min(t_a,t_b)δ_ij. The challenge tests spatial indices `p.2 = q.2`, not time
indices, and the mean repeats `x p.2` for every time slot. Flattening pairs
(a,i) into Euclidean coordinates does not change the distribution. `WithLp.toLp 2`
is the canonical coordinate retyping, not a projection discarding coordinates.
The source's sorted-list convention is inessential: permuting time blocks gives
arbitrary lists; repeated times are retained as duplicated random variables.

## Binder table

Common inputs below occur in all three targets. Fields of the local pre-Brownian
bundle and of the upstream law conclusions are exposed explicitly.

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
| `IsGaussianProcess B P` (part 1 conclusion) | source | Joint Gaussianity of every finite time marginal, not marginal Gaussianity alone. |
| Its `hasGaussianLaw` field | source | Every finite-time vector has a Gaussian law. |
| Its finite time set `I` | source | All finite observation sets. |
| Its nested `HasGaussianLaw.aemeasurable` | ruled (plan.md section 14, general measure spaces) | AE-measurability of the full vector, handled by the finite representative argument below. |
| Its nested `HasGaussianLaw.isGaussian_map` | source | The pushforward is genuinely Gaussian. |
| `s : ℝ≥0` (part 2) | source | First time, including zero. |
| `t : ℝ≥0` (part 2) | source | Second time, unordered relative to s. |
| `i : Fin n` (part 2) | source | First coordinate. |
| `j : Fin n` (part 2) | source | Second coordinate. |
| `ω` in the two covariance arguments | typing | Sample-space variable. |
| `k : ℕ` (part 3) | source | Number of observations. |
| `t : Fin k → ℝ≥0` (part 3) | source | All time lists; source order removed by permutation, not a new assumption. |
| `ω` in the part 3 random vector | typing | Sample-space variable. |
| `p : Fin k × Fin n` in the random vector | typing | Pair indexing all time-coordinate entries. |
| `p` in the mean vector | typing | Repeats the starting coordinate x_i at each time. |
| `p` in the covariance matrix | typing | Row coordinate pair. |
| `q` in the covariance matrix | typing | Column coordinate pair. |
| Part 3 `HasLaw.aemeasurable` | standing | Measurability needed for the law, in the AE convention described below. |
| Part 3 `HasLaw.map_eq` | source | Exact multivariate normal distribution with the specified mean and covariance. |
| Inferred finite Euclidean structures and Borel sigma-algebras | typing | Canonical realization of ℝ^(kn). |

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

## Gaussian definitions and the zero-fallback test

The upstream projective family is defined in
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/GaussianProjectiveFamily.lean:81`
using mean zero and the matrix min(s,t). Its positive-semidefiniteness lemma
at line 66 uses the Gram matrix of interval indicators, matching the source.
The final law uses
`.lake/packages/mathlib/Mathlib/Probability/Distributions/Gaussian/Multivariate.lean:166`.
That definition really does collapse to a Dirac mass for a matrix that is not
positive semidefinite, so merely recognizing its name would not suffice.

For the actual matrix C in this target, for every real vector u indexed by
(a,i), choose R at least all observation times. Then

uᵀCu = Σ_i ∫₀ᴿ (Σ_a u_(a,i) 1_[0,t_a](r))² dr ≥ 0.

This identity follows by expanding the finite sum and using the length of the
intersection of [0,t_a] and [0,t_b], namely min(t_a,t_b). C is symmetric.
This proves positive semidefiniteness without appealing to the target theorem
or to a claimed implementation. It works for repeated/unordered times, zero
times, and empty index sets. The square-root construction therefore has mean M
and covariance C, with characteristic function exp(i⟨u,M⟩−uᵀCu/2), exactly
(2.2.3). Singular covariance is a genuine degenerate Gaussian, not the invalid
matrix fallback.

Definition assessment of the Gaussian law expressions: body PASS (pushforward
of standard Gaussian by M+C^(1/2)y on this positive-semidefinite matrix);
carrier PASS (the finite Euclidean space of all coordinate pairs);
representatives PASS (canonical coordinate equivalence, no quotient choices);
characterization PASS (the characteristic function uniquely determines the
source's normal law); arbitrary-choice check PASS (canonical positive matrix
square root, with the invalid-matrix branch ruled out explicitly).
`IsGaussianProcess` requires a Gaussian law for every finite time set.
In finite dimension, the definition via all real continuous linear functionals
is equivalent to multivariate Gaussianity; finite moments and the characteristic
function give the same parameters. No abstract infinite-dimensional Gaussian
regularity is being assumed.

## Independent proof, integrability, and boundaries

For a fixed finite collection of times each centered coordinate block is a
Gaussian vector by hB's scalar law field. Independence of the coordinate paths
makes these blocks independent. Their joint vector is therefore Gaussian;
permuting coordinates and translating by x gives Gaussianity of the vector of
B values. Within one coordinate the covariance is min(s,t); distinct coordinate
blocks are independent, hence have zero covariance. Every evaluation has a
finite second moment, and Cauchy–Schwarz makes every covariance product
integrable. Thus the covariance integral is an ordinary finite expectation,
not Mathlib's default zero for a nonintegrable function. These facts identify
the law as N(M,C). They require neither continuous paths nor a complete sample
space: choosing measurable representatives for finitely many evaluations and
using their AE equality proves the extension allowed by plan.md section 14.

The mean vector and covariance matrix are explicit functions of x,n,k,t. There
are no extra constants allowed to depend on B, ω, or a test vector u. Distinct
realizations satisfying the same hB have the same finite laws, as the source
requires. For s=0 or t=0 the covariance is zero since B₀=x almost surely.
When observation times repeat, the joint vector has corresponding equal entries
and the matrix has the required singular blocks. In dimension zero there are
no coordinate covariance instances to assert, while the Gaussian law of the
unique vector remains a probability law. For k=0 the finite vector is again
unique. Empty products do not admit arbitrary P because hB forces mass one.

Vacuity checks pass via Wiener measure and the translated product construction.
The target is not merely the statement that each B_t is individually normal:
part 1 gives every finite joint law, part 2 specifies every covariance entry,
and part 3 identifies the entire distribution with the prescribed parameters.
Readability passes with pair-index notation explained. There is no fderiv,
division by zero, compact-support surrogate, L-infinity duality assertion or
weak-L-one-compactness claim. The substantive total-function risk was the
Gaussian square root, which the explicit Gram argument resolves.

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
