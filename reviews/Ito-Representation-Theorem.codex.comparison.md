# Fidelity comparison: Itô representation theorem

## Source premises reconstructed before reading the note or Lean

The source is `literature/books/foundations/Oksendal2003.pdf`, Theorem 4.3.3,
printed pp. 52–53 (PDF pp. 83–84), with the standing definitions on printed
pp. 8, 25 and 34–35. The theorem pages were also inspected as rendered images.
This section was written before opening the audited note, its Lean, or its challenge.

* Fix a complete probability space `(Ω, F, P)` and an n-dimensional Brownian motion
  `B`, starting at zero; n is a positive finite dimension. The section gives its
  proof for n = 1 and explicitly states the result for general n.
* `F_t^(n)` is the completed natural filtration of B, not an arbitrary filtration
  for which B is Brownian (Definition 3.1.2, p. 25).
* Fix a finite time horizon T. The surrounding density argument takes T > 0.
* For every real random variable F measurable for `F_T^(n)` with `E[F²] < ∞`,
  there exists an integrand `f : [0,∞) × Ω → R^n` in `V^n(0,T)` such that
  `F = E[F] + ∫₀ᵀ f dB` almost surely.
* Membership in V means joint measurability, adaptedness to B's natural
  filtration, and `E[∫₀ᵀ |f|² dt] < ∞`. Definition 3.3.1 builds the vector
  version componentwise from Definition 3.1.4.
* The integrand may depend on the probability space, Brownian motion, T and F.
  It is unique modulo equality for Lebesgue × P almost every `(t,ω)` on `[0,T]`;
  the uniqueness paragraph on p. 53 expressly states this equivalence, not
  pointwise uniqueness and not uniqueness outside the integration interval.
* The expectation and stochastic integral have their ordinary integrable/L²
  meanings, and no martingale representation property is an assumption. This
  theorem proves it from Brownian natural-filtration structure. Theorem 4.3.4
  immediately following is a distinct, whole-process martingale statement.

## Verdict and correspondence

Verdict: PASS

The actual challenge statements give the scalar case of Theorem 4.3.3, with
existence and uniqueness separated, and express its integrand class and its
almost-everywhere uniqueness correctly. This is a fidelity verdict on the two
statements, not a claim that their `sorry` proofs have been completed.

The citation `MR2001996` resolves in `bibliography/mfgv10_nn.bib:11622` to the
2003 sixth edition of Øksendal, *Stochastic Differential Equations*. Theorem
4.3.3 and formula (4.3.6), including the uniqueness qualification in its proof,
match the cited PDF. The source's preliminary sentence on p. 52 about every
F being represented “this way” must be read with the immediately following
formula (4.3.6), which includes E[F]; the note and Lean correctly include it.

The note's Statement explicitly says real Brownian motion. Its Fidelity
section explicitly identifies the n = 1 restriction and points to a separate
multidimensional note. This meets the restricted-case rule in `plan.md`
section 7; it does not claim that these two targets cover the n-dimensional
result or Theorem 4.3.4. No endpoint at T = 0 is lost. No positivity assumption
on T, unexplained smoothness of F, assumed density theorem, or assumed
representation property is inserted.

The actual declarations are in
`Challenges/AnalysisBase/Stochastic/MartingaleRepresentation.lean:42` and
`Challenges/AnalysisBase/Stochastic/MartingaleRepresentation.lean:57`.
Their statement parameters agree with the note. In particular line 48 has
`hFm : Measurable[ℱ T] F`: terminal-natural-filtration measurability is present.
The generated signature in the note renders this as `Measurable F`, hiding
its implicit measurable-space argument. I checked the source declaration
instead of treating that abbreviated rendering as ambient measurability.
Terminal measurability is essential: an independent mean-zero random sign
adjoined to a Wiener space cannot be represented by an integral adapted to
B's natural filtration. That example is excluded by the actual `hFm`.

## Binder and hypothesis inventory

Rows labeled “both” occur separately in both audited declarations; E means
existence and U uniqueness. Conclusion binders and their constraints are
included, and the project-defined elementary-generator bundle reached by
`itoIntegral` is expanded below. All sample variables are dummy quantified
variables, not constants on which a uniform bound is allowed to depend.

| Binder or hypothesis | Classification | Meaning and justification |
| --- | --- | --- |
| Both: universe level of Ω | typing | No mathematical restriction. |
| Both: Ω | standing | Source probability sample space, p. 8. |
| Both: mΩ : MeasurableSpace Ω | ruled (plan.md section 14, general measure theory) | The source takes a complete ambient probability space; the measurable-null-set formulation also works without ambient completeness, as proved in the sketch below. |
| Both: B : nonnegative time → Ω → ℝ | ruled (plan.md section 7, restricted statements) | Explicitly disclosed n = 1 case of the source's Brownian motion. |
| Both: P : Measure Ω | standing | Source probability law; probability is entailed by hB, rather than a missing instance assumption. |
| Both: hB : IsPreBrownianReal B P | standing | Centered Brownian finite-dimensional laws; continuity for E is separately hBc. |
| hB.hasLaw, the sole field of upstream IsPreBrownianReal | standing | Every finite set of times has the Brownian Gaussian joint law. It entails P(Ω) = 1 and B₀ = 0 almost surely. |
| hB.hasLaw: finite set I of nonnegative times | standing | Universally quantified finite-dimensional distributions. |
| Both: hBm | standing | Each B_t is strongly measurable, equivalent to measurable for the real-valued target; in E it also follows from hBj. |
| Both: time t universally quantified in hBm | standing | Every nonnegative time, with no bound or exceptional times. |
| E: hBj | standing | Joint measurability of Brownian motion, consistent with the source's continuous-version convention, pp. 13–15. |
| E: hBc | standing | Almost every entire Brownian path is continuous. |
| E: ω quantified almost surely in hBc | standing | A single full-measure set for continuity of the entire path. |
| Both: ℱ : Filtration nonnegative-time mΩ | standing | Increasing family of sub-sigma-algebras of the ambient measurable space. |
| Both: hℱ | standing | Definition 3.1.2: natural Brownian filtration augmented by the ambient measurable P-null sets. |
| Both: time t universally quantified in hℱ | standing | Filtration identity at every nonnegative time. |
| Both: null-set variable s in hℱ | standing | All ambient measurable sets of P-measure zero, not extra random information of positive probability. |
| Both: T : nonnegative real | ruled (plan.md section 14, general measure theory) | Finite horizon with the valid zero-horizon extension proved below. |
| Both: F : Ω → ℝ | source | Real terminal random variable; U can infer its integrability from either representation. |
| E: hFm : Measurable[ℱ T] F | source | F is measurable for the terminal Brownian filtration, not merely ambient measurable. |
| E: hF : MemLp F 2 P | source | E[F²] is finite, including a.e. strong measurability. |
| E conclusion: existential f | source | Integrand witness in V(0,T), allowed to depend on B, P, ℱ, T and F. |
| E conclusion: joint measurability of f | source | Definition 3.1.4(i). |
| E conclusion: Adapted ℱ f | source | Definition 3.1.4(ii), all times. |
| E conclusion: MemLp of uncurry f under timeVolume 0 T × P | source | Definition 3.1.4(iii), square-integrable process on the integration interval. |
| E conclusion: a.e. representation equality | source | Formula (4.3.6), interpreted as equality of random variables a.s. |
| U: f₁ | source | First candidate representative of an integrand in V(0,T). |
| U: f₂ | source | Second candidate representative of an integrand in V(0,T). |
| U: hf₁m | source | First candidate is jointly measurable. |
| U: hf₁a | source | First candidate is adapted. |
| U: hf₁ | source | First candidate is square integrable on [0,T] × Ω. |
| U: hf₂m | source | Second candidate is jointly measurable. |
| U: hf₂a | source | Second candidate is adapted. |
| U: hf₂ | source | Second candidate is square integrable on [0,T] × Ω. |
| U: h₁ | source | First candidate satisfies the asserted representation. |
| U: h₂ | source | Second candidate satisfies the asserted representation. |
| Both: sample variable ω in each a.e. equality | source | Equality outside a P-null set, not literal pointwise equality. |
| Both: integration variable ω′ in E[F] | typing | Bound variable of the expectation under the same P. |
| U conclusion: (t,ω) in product-a.e. equality | source | Uniqueness only for Lebesgue × P almost every pair on [0,T] × Ω, p. 53. |
| U: continuity/joint-measurability assumptions on B are omitted | ruled (plan.md section 14, general measure theory) | The isometry and uniqueness proof use finite-dimensional Brownian laws and measurable coordinates only; proof below. |
| U: no separate measurable/L² assumptions on F | ruled (plan.md section 14, general measure theory) | Either representation entails F ∈ L²(P); proof below. |

The following inventory covers the project definitions in the transitive
statement closure, located in
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`–164. Repeated inherited
parameters have the classifications above. Although `ElementaryGen` appears
inside a definition rather than as an explicit theorem hypothesis, its
restrictions cannot be ignored when checking what the integral means.

| Binder or hypothesis | Classification | Meaning and justification |
| --- | --- | --- |
| timeVolume: S | source | Interval lower endpoint in Definition 3.1.4; specialized to 0 in these targets. |
| timeVolume: T | source | Interval upper endpoint. |
| itoClass: ℱ | standing | The filtration to which its representatives are adapted. |
| itoClass: P | standing | The underlying probability measure in this application. |
| itoClass: S | source | Lower interval endpoint. |
| itoClass: T | source | Upper interval endpoint. |
| itoClass.carrier: L² class F | source | Square-integrable process modulo product-a.e. equality. |
| itoClass.carrier: existential representative f | source | A jointly measurable adapted version, Definition 3.1.4. |
| itoClass.carrier: measurability conjunct | source | Joint measurability in time and sample. |
| itoClass.carrier: adaptedness conjunct | source | Every section is measurable for the corresponding filtration. |
| itoClass.carrier: a.e. equality conjunct | source | Representative describes this L² class. |
| itoClass.zero_mem′ | typing | Proved submodule law, not an additional mathematical assumption. |
| itoClass.add_mem′ | typing | Proved closure under addition. |
| itoClass.smul_mem′ | typing | Proved closure under real scaling. |
| ElementaryGen parameter ℱ | standing | Coefficients use the Brownian past. |
| ElementaryGen parameter S | source | Lower interval endpoint. |
| ElementaryGen parameter T | source | Upper interval endpoint. |
| ElementaryGen.a | source | Left endpoint of one elementary interval. |
| ElementaryGen.b | source | Right endpoint of that interval. |
| ElementaryGen.e | source | Random scalar coefficient. |
| ElementaryGen.le_a | source | S ≤ a. |
| ElementaryGen.a_le_b | source | a ≤ b; a zero-length generator has no effect. |
| ElementaryGen.b_le | source | b ≤ T. |
| ElementaryGen.measurable_e | source | Coefficient is measurable for ℱ_a, equation (3.1.9). |
| ElementaryGen.bounded_e | source | Bounded generators used for Lemma 3.1.5 and the truncation/density construction on pp. 26–28. |
| ElementaryGen.bounded_e: existential C | source | A bound for this coefficient; it need not be uniform over all generators. |
| ElementaryGen.bounded_e: universal ω | source | Pointwise bounded representative; truncation supplies such representatives. |
| ElementaryGen.process: g | source | The elementary term e(ω) 1_[a,b)(t), equation (3.1.9). |
| ElementaryGen.process: t | typing | Evaluation at a time. |
| ElementaryGen.process: ω | typing | Evaluation at a sample point. |
| ElementaryGen.toLp: g | source | The elementary process whose L² class is taken. |
| ElementaryGen.toLp: P | standing | Product norm uses Lebesgue measure and this P. |
| ElementaryGen.toLp: branch proof of MemLp | typing | Total-definition guard; always true here by boundedness and finite time/probability measure. |
| ElementaryGen.integral: g | source | One elementary stochastic integral. |
| ElementaryGen.integral: B | standing | The driving Brownian motion. |
| ElementaryGen.integral: P | standing | Random-variable L² space. |
| ElementaryGen.integral: branch proof of MemLp | typing | Always true here: bounded e times a square-integrable Gaussian increment. |
| elementaryEmbedding: ℱ | standing | Selects the adapted elementary generators. |
| elementaryEmbedding: P | standing | Specifies the L² product space. |
| elementaryEmbedding: S | source | Lower integration endpoint. |
| elementaryEmbedding: T | source | Upper integration endpoint. |
| elementaryEmbedding: finitely supported real coefficients on generators | source | Finite linear combinations of elementary terms; common refinements give the usual partition presentation. |
| elementaryIntegral: B | standing | The same Brownian integrator. |
| elementaryIntegral: ℱ | standing | Same elementary adaptedness condition. |
| elementaryIntegral: P | standing | Same random-variable probability law. |
| elementaryIntegral: S | source | Same lower endpoint. |
| elementaryIntegral: T | source | Same upper endpoint. |
| elementaryIntegral: finitely supported real coefficients on generators | source | Linear extension of equation (3.1.10). |
| elementaryClosure: ℱ | standing | Elementary adaptedness uses this filtration. |
| elementaryClosure: P | standing | Closure in the appropriate product L² norm. |
| elementaryClosure: S | source | Lower endpoint. |
| elementaryClosure: T | source | Upper endpoint. |
| itoIntegralCLM: B | standing | Same Brownian integrator. |
| itoIntegralCLM: ℱ | standing | Same filtration. |
| itoIntegralCLM: P | standing | Same probability measure. |
| itoIntegralCLM: S | source | Lower endpoint. |
| itoIntegralCLM: T | source | Upper endpoint. |
| itoIntegralCLM: element of elementaryClosure | ruled (owner decision ST2 in docs/STOCHASTIC_PLAN.md) | Itô integral first defined on the closure, as a continuous linear map. |
| itoIntegralCLM: codRestrict membership proof | typing | Range is contained in its closure; this is proved, not assumed. |
| itoIntegral: B | standing | Same Brownian integrator. |
| itoIntegral: ℱ | standing | Same filtration. |
| itoIntegral: P | standing | Same probability measure. |
| itoIntegral: S | source | Lower endpoint. |
| itoIntegral: T | source | Upper endpoint. |
| itoIntegral: process f | source | A representative of the integrand. |
| itoIntegral: guard h asserting MemLp f | typing | Witnesses square integrability, explicitly present in all relevant target inputs or outputs. |
| itoIntegral: guard hf asserting class membership in elementaryClosure | ruled (owner decision ST2 in docs/STOCHASTIC_PLAN.md) | Domain test; density of bounded elementary adapted processes makes it true for the stated V integrands. |

The `IsFilteredPreBrownianReal` structure is not an implicit hypothesis of
these targets and is not imported by the specification they use. Its
mathematical property is derivable: `hℱ` makes B adapted; independent
Brownian increments are independent of the natural past and remain so after
adding measurable null sets. No representation theorem is hidden in a
bundle. The fields of Mathlib's filtration (sigma-algebras, monotonicity and
inclusion in mΩ) express the source's filtration convention.

## Definition semantics and fallback checks

**Bodies: pass for these uses.** `timeVolume` is the pullback of real Lebesgue
measure to the nonnegative axis, restricted to [S,T]. Inclusion of the two
endpoints does not change Lebesgue integrals. `ElementaryGen.process` uses
[a,b), so adaptedness is correct even at the left endpoint. Its integral is
exactly e(B_b−B_a), and finite sums give equation (3.1.10). The closure and
continuous extension implement Definition 3.1.6.

**Carriers/types: pass.** Integrands are real, time is nonnegative, and the
random-variable output is `Lp ℝ 2 P`. Returning an L² class rather than a
pointwise canonical representative is the accepted choice ST2 in
`docs/STOCHASTIC_PLAN.md`. Product-a.e. equality matches the source's precise
uniqueness claim. There is no claim to recover the integrand after T.

**Independence of representatives: pass.** For elementary sums, the Itô
isometry gives `‖I(e)‖₂ = ‖e‖₂`, so two presentations of the same product-L²
class have the same integral class. The map factors through that quotient
and extends uniquely to its closure. `MemLp.toLp` is insensitive to the
particular proof of membership and to a.e. changes in the representative.
The evaluation of the resulting L² class is used only under an a.e.
equality, so the representative selected by Mathlib has no effect.

**Characterization: pass under the stated assumptions.** The source's
bounded elementary approximation, truncation and causal time-smoothing
show that the class of every jointly measurable adapted square-integrable
process lies in `elementaryClosure`. Conversely a sufficiently fast L²
convergent sequence of elementary processes has a jointly measurable
adapted representative: take its pointwise limit where the limit exists,
and zero otherwise. The existence set at each t is ℱ_t-measurable. Thus the
closure is exactly V modulo product-a.e. equality, not merely some
compatible smaller subspace. This equality is a theorem obligation in the
library, not an extra hypothesis assumed by these targets.

**Arbitrary choices and junk values: pass for these uses.** The actual
specification has three relevant kinds of zero fallback, and each is
inoperative on the stated domain:

1. `ElementaryGen.toLp` and `.integral` take their nonzero branches: bounded
   coefficients are square integrable on a finite interval/probability
   space, and their products with Brownian increments are in L²(P).
2. `LinearMap.extendOfNorm` internally tests existence of a bound before
   extending a quotient map. The isometry supplies that bound with C = 1;
   dense range into `elementaryClosure` is true by construction. Thus the
   zero fallback of `compLeftInverse` is not being used to prove an identity.
3. `itoIntegral` tests both square integrability and closure membership.
   These follow respectively from the displayed V hypotheses and the
   density argument above. Hence distinct integrands cannot be collapsed
   to zero by the out-of-domain branch in the uniqueness target.

In E, F ∈ L²(P) and P is a probability measure, so E[F] is a genuine
integral. In U, the two equality hypotheses themselves imply F is equal
a.e. to a real constant plus an L² random variable, hence F ∈ L²(P) and
F is integrable. Thus the absence of an explicit `hF` in U does not exploit
the zero convention for nonintegrable expectations. No division,
`fderiv`, or unproved differentiability premise occurs in either target.

## Proof sketches for generalizations and endpoint

The source's Brownian hypotheses and natural filtration imply P(Ω) = 1,
B₀ = 0 a.s., adaptedness and independence of future increments from the
past. Those facts suffice for the elementary isometry. Enlarging the raw
natural filtration by ambient measurable null sets preserves independence
and does not change any L² equivalence class of terminal random variables.
Ambient completeness is therefore unnecessary here: replace an
augmented-natural measurable terminal variable by a raw-natural measurable
representative; approximate it by cylinder functions of B; use the source's
exponential density and representation argument on these functions. Take
fast convergent elementary integrand approximations and define their
pointwise limit to be zero at all points of nonconvergence. This operation
uses only measurable sets already present, and yields joint measurability
and adaptedness at every t as explained above. It supplies the same L²
limit without adjoining nonmeasurable subsets of null sets. This proves
the general-measure version and identifies its use: Brownian processes
and terminal variables represented on arbitrary measurable sample spaces.

For U, subtract h₁ and h₂. The expectation constants cancel and the genuine
Itô integral of f₁−f₂ is zero a.s. The isometry makes the product-L² norm of
f₁−f₂ zero, giving exactly the asserted product-a.e. equality. Isometry uses
only the measurable finite-dimensional Brownian laws, not continuous
paths. This proves the explicitly disclosed weakening of Brownian
regularity for U. The same hypotheses imply F ∈ L² as argued above, so
omitting its separate integrability assumptions is harmless.

For T = 0, `timeVolume 0 0` is the zero measure and the stochastic integral
is zero. The augmented natural sigma-algebra at time zero is P-trivial,
since B₀ = 0 a.s. Thus terminal-measurable F is constant a.s., equal to
E[F], and f = 0 proves existence. Product-a.e. uniqueness on the
zero-measure interval is exactly the correct degenerate conclusion.

For T > 0, the source's proof gives more than formal satisfiability:
exponentials of deterministic Brownian integrals have explicit integrands;
the isometry makes the mean-zero integral range closed; exponential
density then gives every centered F. The witness may depend on all data
B, P, ℱ, T, F and on representative choices, but only its product-a.e.
class is unique. There is no hidden uniform bound or witness independent
of F. This is the full scalar terminal representation theorem, not a
weak intermediate target substituted for it.

## Non-vacuity, readability, mechanical warnings and validation

On canonical Wiener space with its completed Wiener measure, the coordinate
process and its natural augmented filtration satisfy all Brownian and
filtration assumptions. For any finite T, F = B_T and f = 1_[0,T) give a
nonconstant example when T > 0; E[B_T] = 0 and the elementary integral is
B_T−B₀ = B_T a.s. F = 1 and f = 0 give the constant example. These are
mathematical witnesses; no new compiled Lean witness is claimed in this
audit. The existence of Brownian motion is a separate project obligation,
not an assumed theorem encoded in the targets.

Every hypothesis translates into ordinary probability terminology. Real
scalars and a finite time interval keep the statement readable; the L²
carrier supplies completeness. The known traps concerning compact support
inside an open domain, L-infinity duality and weak subsequences from L¹
boundedness do not arise. The vector-target trap is avoided by the explicit
scalar restriction; no vector-valued representation is claimed here.

The parent audit ran `mfg.py coherence` against the confirmed current
export: 1839 notes, 0 problems, no warning lines for any audited note,
and only the project-wide missing-upstream-note summary. Independently,
I applied `coherence.disguised_theorems` read-only to both selected exported
challenge closures; both returned an empty warning list. The local closure
contains no argument-free Prop definition. The source code and full
`ItoIntegral` closure were read, not only the pretty-printed signatures.
No other system's comparison or seeded-test fixture was read.

The read-only `mfg.py audit-form` check accepted this comparison after correcting
the form of the ST2 ruling citations. No audit/approval record, source, challenge
or note was changed by this audit.
