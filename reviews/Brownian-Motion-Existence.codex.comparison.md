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

Section 2.2, pp. 12–15: for every finite dimension n and starting point
x ∈ ℝⁿ there exists a probability space and a process B indexed by t≥0,
with all coordinate variables measurable, starting at x almost surely, and
finite-dimensional laws (2.2.2). Positive time increments have centered normal
laws with covariance (t−s)I and disjoint successive increments are independent.
The construction first gives the finite-dimensional laws; (2.2.14) and
Theorem 2.2.3 provide a continuous version. The canonical continuous-path-space
realization can have every sample path continuous. The law and process witnesses
may depend on n and x. In dimension one, x=0 gives standard real Brownian motion.
The p. 14 discussion says future increments are independent of the past; the
natural filtration supplies a filtration version. Joint measurability follows
from measurable evaluations and continuous paths, not from continuity in ω.

## Source against note and note against Lean

Verdict: PASS — all three existence conclusions contain the probability,
measurability, full Brownian-law and path-continuity information claimed in the
note. The natural-filtration corollary has no extra input hypothesis.

Compared `vault/AnalysisBase/Stochastic/Brownian-Motion-Existence.md` with
`Challenges/AnalysisBase/Stochastic/BrownianExistence.lean:31`,
`Challenges/AnalysisBase/Stochastic/BrownianExistence.lean:41`, and
`Challenges/AnalysisBase/Stochastic/BrownianExistence.lean:51`.
The source's canonical continuous-path-space discussion supports an all-paths
continuous realization, although its modification theorem initially gives AE
continuity. The note plainly states the strengthening. Real-valued or finite
Euclidean measurable maps are strongly measurable, so the first two targets
have exactly the advertised measurable evaluations. The third target asks for
product measurability of `Function.uncurry B`, not merely separate measurability.

A supplementary check of the cited Chapter 3 context found Definition 3.1.2,
p. 25, adds null sets to the natural filtration. The third target asks only for
some filtration, and the note explicitly says this is the unaugmented natural
filtration, with augmentation covered separately. It does not purport to
characterize all filtrations in Section 3.3: that section assumes a martingale
condition, whereas this bundled predicate requires independent increments
relative to the filtration. For this existence claim the natural filtration
satisfies the stronger condition by the source's p. 14 independence statement.

## Binder table

Common existential binders are listed once with their occurrences stated;
all fields of local structures, including inherited ones, are expanded.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| `Ω : Type` (existential in each target) | source | A sample space is to be constructed, not given. |
| Lowest universe for Ω | typing | A continuous real path space, and each finite product of it, fit in Type. |
| Measurable structure `mΩ` (existential in each target) | source | Sample sigma-algebra. |
| `P : Measure Ω` (existential in each target) | source | A measure to be constructed. |
| `B` (existential in each target) | source | A process for all nonnegative times on that same space. |
| `IsProbabilityMeasure P` (each target) | source | Normalization is a conclusion, not an assumed Brownian model. |
| `t : ℝ≥0` in the evaluation measurability clauses (parts 1 and 2) | source | Every time, including zero. |
| `StronglyMeasurable (B t)` (parts 1 and 2) | standing | Equivalent to Borel measurability here. |
| `ω : Ω` in each continuity clause | source | Each sample path of the chosen canonical realization. |
| `∀ ω, Continuous (B · ω)` (each target) | source | Canonical continuous-path realization described on pp. 12–13. |
| Fixed real dimension and start 0 (part 1) | ruled (plan.md section 7, disclosed restricted statements) | Explicitly the scalar case; part 2 supplies the general n,x existence. |
| `IsBrownianReal B P` (part 1) | source | Full scalar Brownian laws and continuity. |
| Inherited `IsBrownianReal.toIsPreBrownianReal` | source | Full scalar finite-dimensional Brownian laws. |
| Scalar `.hasLaw` field | source | Every finite-dimensional marginal, not just each single-time law. |
| `I : Finset ℝ≥0` in that scalar field | source | Every finite time set. |
| `HasLaw.aemeasurable` in the scalar field | standing | Required random-variable measurability, strengthened explicitly in this target. |
| `HasLaw.map_eq` in the scalar field | source | Prescribed centered normal law with min covariance. |
| `IsBrownianReal.cont` | source | Almost-sure continuity, already implied by the all-paths clause. |
| `n : ℕ` (part 2) | source | Arbitrary finite dimension. |
| `x : EuclideanSpace ℝ (Fin n)` (part 2) | source | Arbitrary deterministic starting point. |
| `IsBrownianMotion B x P` (part 2) | source | Vector Brownian motion, in the coordinate form (2.2.15). |
| Local `.toIsPreBrownianMotion` field | source | Underlying law predicate. |
| Local `.isPreBrownianReal_coord` field | source | Every centered coordinate has the scalar Brownian laws. |
| `i : Fin n` in `.isPreBrownianReal_coord` | source | Each spatial coordinate. |
| Scalar `.hasLaw` inside each coordinate | source | All time marginals of that centered coordinate. |
| `I : Finset ℝ≥0` inside each coordinate law field | source | Every finite collection of times. |
| Scalar `HasLaw.aemeasurable` inside each coordinate | standing | AE-measurability of each finite random vector. |
| Scalar `HasLaw.map_eq` inside each coordinate | source | Its centered Gaussian law. |
| Local `.iIndepFun_coord` field | source | Whole coordinate paths independent, (2.2.15). |
| Local `.cont` field | source | AE vector path continuity. |
| `ℱ : Filtration ℝ≥0 mΩ` (existential, part 3) | source | A history filtration, as on pp. 14 and 25. |
| Filtration `.seq` | source | Sigma-algebra at every time. |
| Filtration `.mono'` | source | History increases with time. |
| Filtration `.le'` | standing | History is a sub-sigma-algebra of the ambient one. |
| `Measurable (Function.uncurry B)` (part 3) | source | Joint measurability; follows for the continuous realization. |
| Product arguments `(t,ω)` of `uncurry B` | typing | Encoding of the jointly measurable map. |
| `IsFilteredPreBrownianReal B ℱ P` (part 3) | source | Brownian noise for a suitable history filtration. |
| Filtered `.toIsPreBrownianReal` | source | Full scalar Brownian laws. |
| Filtered inherited `.hasLaw` | source | Every finite-dimensional Brownian law. |
| `I : Finset ℝ≥0` in the filtered inherited law field | source | All finite observation sets. |
| Inherited `HasLaw.aemeasurable` (part 3) | standing | Random-variable measurability; explicit joint measurability is stronger. |
| Inherited `HasLaw.map_eq` (part 3) | source | Exact scalar Brownian marginal law. |
| Filtered `.adapted` | source | B_t is measurable for ℱ_t. |
| `t` in `.adapted` | source | Every nonnegative time. |
| Filtered `.indep_sub` | source | Future increments independent of the past, p. 14. |
| `s` in `.indep_sub` | source | Earlier time. |
| `t` in `.indep_sub` | source | Later time. |
| `s ≤ t` in `.indep_sub` | source | Correct increment orientation; equality gives the constant zero increment. |

## Witness dependence and independent existence argument

The witnesses Ω,mΩ,P,B in part 2 may depend on n and x, and ℱ in part 3 may
depend on the chosen process. There is no claim to a single space uniform over
all x or all dimensions, nor a hidden hypothesis that Brownian motion already
exists. Parts 1 and 3 have no input binders at all: they assert existence.

One mathematical construction verifies satisfiability and the strengthenings.
On the real continuous-path space starting at zero take Wiener measure; the
Kolmogorov finite Gaussian family and its fourth-moment continuity estimate
construct it as in the source. Evaluations are measurable and every path is
continuous by the carrier's definition. For part 2 take n independent copies
and translate their vector by x; for n=0 use the one-point probability space.
For part 3 let ℱ_t be the sigma-algebra generated by evaluations up to t.
The process is adapted by construction, and finite Gaussian independent
increments, followed by the pi-lambda theorem on past cylinders, give
independence from ℱ_s. Joint measurability follows by step approximations in t
converging pointwise along the continuous paths. No choice of a completion of
an uncountable intersection of full-measure events is involved.

The printed source assumes complete probability spaces. The targets do not
assert completeness, a measure-theory convention permitted by plan.md section
14. Completing the constructed measure preserves measurable evaluations,
continuity, finite laws and independence; using the product with the enlarged
sample sigma-algebra preserves joint measurability as well. Augmenting ℱ_t with
null sets preserves the increment independence. Thus the same construction
also gives the source's complete/augmented version. The weaker structural
convention in the target loses no Brownian existence claim, and the note does
not promise a complete or usual filtration in part 3.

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

## Remaining definition and trap checks

`IsBrownianMotion` in `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:50`:
body PASS (pre-Brownian plus AE continuity); carrier PASS (continuous paths in
finite Euclidean space); representatives PASS (B is an actual process, and
indistinguishable versions preserve the predicate; merely timewise AE versions
need not preserve path continuity); characterization PASS (exactly the source's
continuous-version convention); choice PASS (no chosen version hidden in the
predicate).

`IsFilteredPreBrownianReal` in
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34`: body PASS
(the inherited law, adaptedness and independence fields above); carrier PASS
(filtration on the same Ω and ambient measurable structure); representatives
PASS (actual process and sigma-algebras, with no quotient choice); characterization
PASS for Brownian motion relative to a filtration, not for the weaker claim
of being a martingale in an arbitrary filtration; choice PASS (no chosen
filtration embedded in its definition). It is satisfiable by the natural
filtration just constructed. This distinction prevents mistaking Section 3.3's
general martingale hypothesis for the stronger bundled notion.

There is no derivative, density at time zero, or possibly divergent integral
in an existence conclusion. A constant-zero extension on an exceptional null
set in a construction would be harmless only after proving that set null and
preserving all finite laws; the target's full law requirements prevent a bogus
constant process in positive dimension. There is no compact-support, scalar
duality or weak-L-one-compactness assertion. Finite-dimensional targets provide
the needed vector regularity. Readability passes, and the real subcase does not
replace the arbitrary-dimension/start headline theorem, which is part 2.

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
