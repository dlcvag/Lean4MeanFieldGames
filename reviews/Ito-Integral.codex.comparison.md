# Fidelity audit of Ito-Integral

## Premises and quantifiers reconstructed from the source

I used Øksendal, *Stochastic Differential Equations*, the registered
`literature/books/foundations/Oksendal2003.pdf` (printed pagination).

* On a complete probability space take continuous real Brownian motion B
  from zero (§§2.1–2.2, pp. 8–10, 15 and §3.1, pp. 22–23). Fix arbitrary
  finite deterministic 0 ≤ S < T. P and E refer to this starting law.
  The filtration is the Brownian history including null sets. For every
  real f on [0,∞) × Ω jointly Borel × ambient measurable, adapted at every
  t ≥ 0 and satisfying E[∫ from S to T of f² dt] < ∞, define I[f]
  (Definitions 3.1.2–3.1.4, p. 25).
* In (3.1.7)–(3.1.10), pp. 23–26, clip the dyadic grid to S,T. On each
  nonempty [tⱼ,tⱼ₊₁) take a coefficient measurable at tⱼ. For elementary
  processes in V the integral is the sum of those coefficients times
  B(tⱼ₊₁) − B(tⱼ). Lemma 3.1.5 gives the isometry for bounded elementary
  inputs. Steps 1–3 on pp. 27–28 give approximants for every f above.
* Definition 3.1.6, p. 29, (3.1.12)–(3.1.13), takes **any** sequence
  of elementary functions with E[∫ from S to T of (f − φₙ)² dt] → 0.
  Its sums must converge in L²(P) to a single sequence-independent
  value. Corollary 3.1.7 gives its squared norm. This specifies a random
  variable modulo almost sure equality for each interval, with no simultaneous
  pathwise assertion. There is no value prescribed outside V.
* Section 3.3, p. 34, allows an increasing family H to which f is adapted
  and for which B remains a martingale. In particular the history may
  include other Brownian coordinates. This extension still uses the same
  elementary sums and L² limit for square-integrable inputs.

Verdict: PASS

On the source domain the map agrees with every elementary sum and hence
with every limit in (3.1.12). The process definition reaches this map for
every source integrand. Its extra cases, including the zero map when the
bound fails, agree with the Statement.

## Source against note

The PDF hash matches `paper_registry/Oksendal2003.toml` and the citation
`MR2001996` in `bibliography/mfgv10_nn.bib` is to the sixth edition.
The p. 29 citation, limit topology and mean-square approximation criterion
are accurate. The interval L² extension to the closure is the owner's
decision ST2 in `docs/STOCHASTIC_PLAN.md` (17 December 2026), following
`docs/SPEC_CHANGES.md` on 16 December. The note's pending-confirmation
language predates that decision.

The Statement at `vault/AnalysisBase/Stochastic/Ito-Integral.md:15–25`
supplies a general driver, measure and filtration. It specifies a total
operation and distinguishes the bounded and unbounded cases. Its link to
`vault/AnalysisBase/Stochastic/Elementary-Processes.md` matters. The
elementary inputs there are formal finite real combinations. The estimate
uses their **embedded** norm. Outside the Brownian setting one cannot
silently substitute pointwise sums for the separately converted generators.
The sequence-limit description in Fidelity line 39 applies in the book's
setting, or more generally when the estimate holds. It would be false
without that qualification, which the Statement supplies.

## Binders and hypotheses

I use E for the elementary embedding, I for the elementary integral and D
for the closure of the range of E. Shared parameters are listed once.
The tests below are internal branches, not extra caller obligations.
The comparison includes the fields used to build the domain, plus the
Brownian specialization discussed in Behaviour, which is absent from
both definition signatures.

| Binder or hypothesis | Classification |
|---|---|
| Ω, sample type in an arbitrary universe | standing |
| mΩ, ambient measurable space | standing |
| B, real process for every nonnegative time, unrestricted driver | ruled (plan.md section 14, bounded linear extension and docs/SPEC_CHANGES.md, 19 December 2026, itoIntegralCLM) |
| ℱ, filtration supplied separately from B | ruled (docs/SPEC_CHANGES.md, 16 December 2026, §3.1 and plan.md section 14) |
| Filtration.seq, σ-algebra at each time | source |
| Filtration.mono', increasing family | source |
| Filtration.le', each contained in mΩ | source |
| P, arbitrary measure on Ω | ruled (plan.md section 14, general measures) |
| S, nonnegative real | source |
| T, nonnegative real | source |
| Equality of endpoints allowed and no order proof required | ruled (plan.md section 14, restricted measure) |
| F in D, input to the returned continuous linear map | ruled (docs/STOCHASTIC_PLAN.md, owner's decision ST2) |
| f, real process on all nonnegative times and Ω | source |
| Arbitrary input f allowed outside V | ruled (docs/SPEC_CHANGES.md, 16 December 2026, itoIntegral) |
| h, MemLp of uncurried f for exponent 2 and the time-first product | source |
| hf, class of f belongs to D | ruled (docs/STOCHASTIC_PLAN.md, owner's decision ST2) |
| g, a single ElementaryGen with parameters ℱ, S, T | ruled (docs/SPEC_CHANGES.md, 16 December 2026, ElementaryGen) |
| ElementaryGen.a, arbitrary nonnegative left endpoint | ruled (docs/SPEC_CHANGES.md, 16 December 2026, ElementaryGen) |
| ElementaryGen.b, arbitrary nonnegative right endpoint | ruled (docs/SPEC_CHANGES.md, 16 December 2026, ElementaryGen) |
| ElementaryGen.e, real function of ω | source |
| ElementaryGen.le_a, S ≤ a | source |
| ElementaryGen.a_le_b, a ≤ b | source |
| ElementaryGen.b_le, b ≤ T | source |
| ElementaryGen.measurable_e, e measurable for ℱ a | source |
| ElementaryGen.bounded_e, bounded generator as in Lemma 3.1.5 | source |
| ∃ real bound M for this e | source |
| ∀ ω, absolute value of e ω at most M | source |
| t, time of the indicator of [a,b) | source |
| ω, sample in the coefficient and Brownian increment | source |
| Generator process MemLp test before toLp | ruled (docs/SPEC_CHANGES.md, 16 December 2026, L² conversion) |
| Generator increment product MemLp test before integral | ruled (docs/SPEC_CHANGES.md, 16 December 2026, L² conversion) |
| x, finitely supported real combination of generators | ruled (docs/SPEC_CHANGES.md, 16 December 2026, elementaryEmbedding and elementaryIntegral) |
| Real scalar of each term in x | typing |
| Proof that E x lies in D for codRestrict | typing |
| ∃ C in ℝ bounding I relative to E | ruled (docs/SPEC_CHANGES.md, 19 December 2026, itoIntegralCLM) |
| ∀ x, ‖I x‖ ≤ C ‖E x‖ with the same C | ruled (docs/SPEC_CHANGES.md, 19 December 2026, itoIntegralCLM) |
| Brownian specialization, IsFilteredPreBrownianReal.toIsPreBrownianReal | standing |
| Inherited hasLaw for each finite time set, Brownian joint law from zero | standing |
| IsFilteredPreBrownianReal.adapted, measurability of B at each time | source |
| IsFilteredPreBrownianReal.indep_sub, independence from ℱ s | source |
| s, nonnegative past time in indep_sub | source |
| t, nonnegative future time in indep_sub | source |
| s ≤ t in indep_sub | source |

## Note against Lean

In `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64–65`, coercion
of nonnegative reals is a Borel embedding onto a closed half-line, so
comap and restriction give dt on [S,T]. Its mass is max(T − S, 0).
The exponent is 2 in both spaces. Lines 87–144 implement the generators,
the two linear combinations and D. Lines 155–159 restrict the **codomain**
of E to D, with a proof for each x that its image lies in the closure.
Lines 166–170 test f first for `MemLp` and then for membership of its class
in D. There is no test of whether the supplied version is adapted.

### itoIntegralCLM

* **Body — pass.** At the pin, Mathlib
  `Analysis/Normed/Operator/Extend.lean:99–142` defines
  `LinearMap.compLeftInverse` by the displayed uniform bound and
  `extendOfNorm` by extension from the range. If the bound fails the
  range map is zero. Its continuous extension is zero by density. The
  current docstring at lines 146–154 identifies this exact test.
* **Carrier — pass.** The domain is the subspace D with the induced L²
  norm, and the codomain is the complete real space L²(P). These suffice
  for any measure and driver. The map returns an a.s. class for the
  fixed interval. It promises no continuous version in the upper limit.
* **Representatives — pass.** If E x = E y, the bound applied to x − y
  forces I x = I y. Thus I factors through the range. For E xₙ → F
  the estimate on differences makes I xₙ Cauchy. Interleaving two
  approximations gives the same limit. This proves existence, linearity,
  continuity and uniqueness in the general bounded case, including a
  noninjective E. Conversely any continuous extension gives the estimate
  with its operator norm. Without it there is no such extension.
* **Characterization — pass.** In the book's case the isometry gives
  C = 1 and density gives every class in V, as detailed below. The map
  is forced by (3.1.10) and continuity. An arbitrary isometry with the
  same norm identity would not suffice.
* **Choice and junk — pass.** The estimate can depend on B, ℱ, P, S, T,
  never on x. Its witness does not affect the map. Classical decisions,
  quotient lifts and completion select no observable value in the bounded
  case. The unbounded branch is an explicit convention beyond the source.

### itoIntegral

* **Body — pass.** Precisely the two successful tests above lead to
  evaluation at the subtype element. Either failed test returns zero.
  `MeasureTheory/Function/LpSeminorm/Defs.lean:154–161` shows that
  `MemLp` entails a.e. strong measurability as well as finite norm.
* **Carrier — pass.** The argument is an actual curried process and the
  output lies in L²(P). One can vary intervals keeping f fixed, the use
  recorded on 16 December. No pathwise integral is substituted.
* **Representatives — pass.** Product-a.e. equality preserves `MemLp`,
  gives equal `toLp` classes when defined, and preserves the D test.
  Proof witnesses are irrelevant. A change at a single time can spoil
  adaptedness of the supplied function while preserving its integral.
  For B, a.s. equality at each fixed time suffices since each generator
  uses just two evaluations, then uniqueness applies.
* **Characterization — pass.** The source assumptions imply both tests
  and the bound. The value depends only on the interval class and the
  integral map. It need not detect whether a raw version belongs to V.
* **Choice and junk — pass.** Zero outside the domain is disclosed.
  There is no selection of an approximating sequence in the public input,
  nor any reliance on a default Bochner integral of a nonintegrable
  function, division by zero or a derivative convention.

## Why the source domain and values are recovered

In `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34–40`
the relevant properties are the Brownian finite-dimensional laws,
adaptedness and independence of each future increment from the past.
The laws give P mass one. The source history satisfies independence by
independent increments, extension from cylinder events and invariance
under null augmentation. Path continuity plays no role in the L² estimate.
The two definitions themselves assume none of these facts.

For finite P bounded generators are in product L². In the Brownian case
their increment products are in L²(P) as well. Refining at all endpoints
makes the coefficients on disjoint cells measurable at their left ends,
and telescoping preserves each sum. Conditioning at the later left end
kills all cross terms. Each diagonal term is the coefficient's second
moment times the cell length by independence and the increment variance.
This proves ‖I x‖² = ‖E x‖². Empty cells contribute zero. The word
“isometry” refers to the induced map on embedded classes.

The clipped grids of p. 23 are included. Allowing arbitrary endpoints
changes no value. For a bounded generator round both ends up on finer
clipped grids. The old coefficient remains measurable at the new start,
and the vanishing lengths of the endpoint errors give L² convergence
of both processes and sums by the same estimate. A book coefficient on
a positive-length cell is square integrable by (iii). Truncation therefore
converges in the process norm and, by independence, in the increment
product norm. Bounded generators recover even these elementary values.

For clarity, density for finite P needs no extra completion hypothesis.
Truncate f, partition [S,T] into equal cells of length h > 0, put zero
on the first cell and sample f on the preceding cell for each later
cell. Every such coefficient is bounded and measurable by the new left
endpoint. Average the squared error over the sample times. Apart from
the first cell it is bounded by
`(1/h) ∫₀^{2h} ‖f(·) − f(·−u)‖²₂ du` after zero extension in time.
This tends to zero by L² translation continuity (first on time intervals
times measurable sets, then by density). The first cell costs vanishing
mass. Some deterministic choices thus give convergence. Conversely an
a.e. convergent subsequence of elementary approximants gives a jointly
measurable adapted limit by setting it to zero wherever the pointwise
sequence fails to converge. This proves D = V in the required case.
Tonelli identifies (3.1.13) with norm convergence. Continuity gives exactly
(3.1.12), independently of all choices.

## Stress tests, scope and mechanical checks

* On completed Wiener space, f = 1 gives B_T − B_S of squared norm T − S
  for S < T. On a one-point probability space B_t = t gives ordinary time
  integration, bounded by √(T − S) by Cauchy–Schwarz and nonzero on 1.
  Thus the map does not branch on Brownianity. For S = T both spaces of
  time classes and all increments collapse to zero. For T < S, outside
  the note, there are no generators and the time measure vanishes.
* On that one-point space over [0,1] take B_t = 1 for t ≥ 1/2 and zero
  earlier. Unit coefficients on [1/2 − 1/n,1/2) for n ≥ 3 have norm
  tending to zero and integral one. No bound holds, and the map defaults
  to zero. For the other two tests, t ↦ 1/t for positive t on (0,1]
  with value zero at zero fails L². On Wiener space f(t) = B₁ throughout
  [0,1] belongs to L² but lies outside D by positive conditional variance
  at every t < 1 and the adapted representative criterion.
* Each generator has its own two `MemLp` fallbacks at lines 116–125.
  With counting measure on ℕ, constant coefficient one on [0,1) and
  B_t = t, both conversions fail. With probability P and a driver
  increment of infinite second moment only the integral conversion fails.
  For non-s-finite P the **second** factor makes Mathlib's
  `MeasureTheory/Measure/Prod.lean:172` return zero. D is trivial.
  In the note's counting-measure example on ℝ, take the constant full
  filtration so {0} is visible at time zero. The singleton coefficient
  gives E x = 0 and I x of norm one. The estimate fails, exactly as
  stated. None of these fallback mechanisms affects source inputs.
* The scalar construction uses completeness of L²(P), with no vector
  regularity assumption, compact-support inference, duality claim or
  weak L¹ compactness argument. The definition specifies the full
  integral. There is no separate challenge or theorem witness here.
* The proof references in Behaviour and Fidelity need a status caveat.
  In this checkout `docs/ledger.csv` lists `Elementary-Ito-Isometry`,
  `Ito-Integral-Extension` and `Elementary-Processes-Dense` as stated
  with open challenges. The mathematical checks above do not rely on
  a checked Lean proof of these related results.
* `mfg.py coherence` emitted no statement-specific warning or nullary
  Prop. It reported stale book and status editions and 452 upstream
  declarations without notes project-wide. Its upstream listing names
  `LinearMap.codRestrict` and `LinearMap.extendOfNorm` for this note.
  The former changes only the codomain using range inclusion. The latter's
  bound, quotient and zero branch were checked above. Neither assumes an
  unstated theorem.
