# Fidelity audit: Filtering best estimate

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before opening the note or Lean

This section was written first, directly from
`literature/books/foundations/Oksendal2003.pdf`, printed pp. 85–87 and
319–321, before opening the audited note or its Lean/challenge.

The standing setting in §6.1 is a probability space `(Ω,F,P)` supporting the
Brownian drivers for a state `X_t ∈ R^n` and observations `Z_s`. At a fixed
time `t ≥ 0`, `G_t = σ(Z_s : 0 ≤ s ≤ t)` is a sub-σ-algebra of `F`.
Admissible estimators are all `G_t`-measurable `R^n`-valued random variables
`Y` in `L²(P)`, and their loss is `E[|X_t-Y|²]`.

Lemma 6.1.1, p. 87, quantifies over each sub-σ-algebra `H ⊆ F` and each
`F`-measurable `X ∈ L²(P)`. The closed subspace is
`N = {Y ∈ L²(P) : Y is H-measurable}`. Its orthogonal projection `P_N`
satisfies `P_N X = E[X|H]`; equality is of `L²` classes, equivalently almost
sure equality of representatives. The proof states the scalar case and uses
all `H`-measurable indicator functions as tests. Appendix B, Definition B.1,
p. 319 defines conditional expectation for integrable `R^n`-valued random
variables by `H`-measurability and equality of integrals on every `H`-measurable
set, unique almost surely. Thus its vector version is coordinatewise.

Theorem 6.1.2, p. 87 identifies the optimal estimator of (6.1.8)–(6.1.9):
`Xhat_t = P_{K_t} X_t = E[X_t|G_t]`. It uses the Hilbert-space nearest-point
property, so for every admissible `Y`, the conditional expectation has no
larger mean squared error, and any minimizer equals it almost surely. The
state equations and observation dynamics motivate `X_t` and `G_t`; this
projection argument itself requires only `X_t ∈ L²` and `G_t ⊆ F`.
There are no unknown constants and no estimator dependence on information
outside `G_t`; the unique equivalence class depends only on `X_t`, `G_t`,
and `P`.

## Verdict and correspondence

Verdict: PASS

All three targets faithfully express the existence, almost sure uniqueness,
and projection characterization of the source's best estimate. The
replacement of the particular filtering state and observation σ-algebra
by an arbitrary square-integrable random variable and sub-σ-algebra is
explicit in the note and is justified below under `plan.md` §14.
This is a statement-fidelity verdict: the declarations occur only in
`Challenges/AnalysisBase/Stochastic/ConditionalExpectationProjection.lean:50`,
`:62`, and `:74`, with target `sorry`s. No production declarations with
these names were found, and this audit claims no checked proofs.

The citation `MR2001996` in `bibliography/mfgv10_nn.bib:11622` identifies the
sixth edition and matches the supplied book's DOI. The source text at
printed pp. 86–87, including a visual check of p. 87, was compared with
`vault/AnalysisBase/Stochastic/Filtering-Best-Estimate.md:16` and the complete
challenge statements. The finite-dimensional target uses the Euclidean
norm, not the coordinatewise maximum norm. The note's three numbered
claims correspond exactly to the three conclusions at challenge lines
53–55, 68, and 77–79.

Membership of the conditional expectation in the admissible class is part
of the first conclusion; it is not left implicit. Minimality quantifies
over every measurable square-integrable competitor. The second target
requires a candidate to be admissible and minimizes over that same class.
Together these give equality with the infimum in (6.1.8), since the minimum
is attained. The third target identifies its class with the orthogonal
projection. Combining the second and third gives both equalities in
Theorem 6.1.2. No state equation, Gaussianity, or linear observation model
is silently imposed.

The source's dynamical background was also checked at its cross-reference
Theorem 5.2.1, printed p. 70. There the measurable drift and diffusion obey
`|b(t,x)|+|σ(t,x)| ≤ C(1+|x|)` and
`|b(t,x)-b(t,y)|+|σ(t,x)-σ(t,y)| ≤ D|x-y|` for all times in a finite horizon
and all states, for fixed finite constants `C,D`. The initial state is
square integrable and independent of the driving Brownian motion. Section
6.1 takes the state with these growth/Lipschitz conditions, its known
initial distribution independent of `U`, and observations satisfying the
stated growth condition with Brownian driver `V` independent of `U` and
`X_0`, with `Z_0=0`. These assumptions produce the source's particular
admissible state and observation information; the projection theorem uses
only their square integrability and σ-algebra inclusion. The ruled rows
below, rather than a claim that the source has no such background, account
for their removal.

## Binder and hypothesis tables

Write `E` for the existence target `condExp_meanSquareError_le`, `U` for
`ae_eq_condExp_of_meanSquareError_le`, and `Pj` for
`starProjection_lpMeas_ae_eq_condExp_euclidean`. A row naming several targets
lists the identical binder in each; all distinct binders and hypotheses,
including the competitor quantifiers and integral variables, are included.
There is no project-defined structure or bundle in this statement closure.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `E,U,Pj: Ω : Type*` | typing | Carrier of the probability space; the universe introduces no mathematical assumption. |
| `E,U,Pj: mΩ : MeasurableSpace Ω` | standing | The ambient σ-algebra `F`. |
| `E,U,Pj: P : Measure Ω` | ruled (plan.md, section 14, measure theory and functional analysis settings) | An arbitrary probability law rather than only the Brownian-system law; the independent proof below uses no dynamics. |
| `E,U,Pj: [IsProbabilityMeasure P]` | standing | The source is on a probability space. |
| `E,U,Pj: 𝒢 : MeasurableSpace Ω` | ruled (plan.md, section 14, measure theory and functional analysis settings) | Any observation σ-algebra; taking `𝒢=𝒢_t` recovers the source, and the proof below validates this generality. |
| `E,U,Pj: n : ℕ` | source | Finite state dimension of `R^n`; dimension zero is harmless and checked below. |
| `E,U,Pj: h𝒢 : 𝒢 ≤ mΩ` | source | The observation σ-algebra consists of measurable events. |
| `E,U,Pj: X : Ω → EuclideanSpace ℝ (Fin n)` | ruled (plan.md, section 14, measure theory and functional analysis settings) | Any state random variable, not only one produced by (6.1.2); the proof below validates this abstraction. |
| `E,U,Pj: hX : MemLp X 2 P` | source | The state belongs to `L²`, required for the source's Hilbert-space projection. |
| `E: ∀ Y : Ω → EuclideanSpace ℝ (Fin n)` | source | Every candidate estimator, as in (6.1.8)–(6.1.9). |
| `E: Measurable[𝒢] Y` | source | Candidate is based on the observations. |
| `E: MemLp Y 2 P` | source | Candidate has finite second moment and is in `K`. |
| `E: ω : Ω` in both integral lambdas | typing | Bound integration variables for the two mean squared errors; no extra quantifier restriction. |
| `U: Xhat : Ω → EuclideanSpace ℝ (Fin n)` | source | An arbitrary proposed minimizer. |
| `U: hXhatm : Measurable[𝒢] Xhat` | source | The minimizer is an admissible observation-measurable function. |
| `U: hXhat : MemLp Xhat 2 P` | source | The minimizer lies in `L²`. |
| `U: hmin` | source | The candidate has no larger mean squared error than every admissible competitor, equivalent to attaining (6.1.8)'s infimum. |
| `U.hmin: ∀ Y : Ω → EuclideanSpace ℝ (Fin n)` | source | Universal competitor in the minimization property. |
| `U.hmin: Measurable[𝒢] Y` | source | Competitor is observation-measurable. |
| `U.hmin: MemLp Y 2 P` | source | Competitor belongs to `L²`. |
| `U.hmin: ω : Ω` in both integral lambdas | typing | Bound variables of the mean squared errors. |
| `Pj: local Fact (𝒢 ≤ mΩ) := ⟨h𝒢⟩` | typing | The already supplied inclusion is repackaged for typeclass inference, without an extra hypothesis. |

The first conclusion's `Measurable[𝒢] (P[X | 𝒢])` and
`MemLp (P[X | 𝒢]) 2 P` are assertions to be proved, not hidden hypotheses.
`IsProbabilityMeasure`, `MemLp`, `lpMeas`, the Euclidean space, and the
orthogonal projection are Mathlib objects; the project defines no fields
inside them. Real finite-dimensional Euclidean space automatically supplies
its complete Hilbert-space and Borel-measurable structures.

## Proof sketch validating the generality

On any probability space, for each finite `n`, let `K` be the closed
subspace of `L²(P;R^n)` whose classes have `𝒢`-measurable representatives.
Completeness follows either from the usual subsequence argument or by its
isometry with `L²` on the restricted σ-algebra. Let `Q` be its orthogonal
projection and `q=QX`. Test the residual against `1_A e_i` for every
`A ∈ 𝒢` and every coordinate `i`. These tests belong to `K` since `P` is
finite. Each coordinate of `q` has the same integral as the corresponding
coordinate of `X` on `A`, hence `q=E[X|𝒢]` almost surely by Appendix B's
characterization. Choose a measurable representative of this class; the
conditional expectation supplies one.

For every admissible `Y`, orthogonality gives
`E‖X-Y‖² = E‖X-q‖² + E‖q-Y‖²`. All three integrands are integrable by
square integrability. The nonnegative last term proves optimality. If
`Xhat` minimizes, use the competitor `Y=q`; the same identity forces
`E‖q-Xhat‖²=0`, hence `Xhat=q` almost surely. This proves all three targets
and covers any `X` and `𝒢` meeting the stated assumptions. When `n=0`, the
target is the zero vector space, every loss is zero, and its sole function
is the unique estimator. No positive-dimension endpoint is lost. No
Brownian, independence, SDE, Gaussian, or linear-observation hypothesis is
used. This reusable measure/Hilbert-space abstraction is exactly the kind
allowed by `plan.md` §14 and has the explicit filtering use given in the
note.

## Definition checks

- **Bodies: PASS.** `EuclideanSpace ℝ (Fin n)` uses the Euclidean inner
  product. `MemLp` asserts finite `eLpNorm`, which at exponent 2 entails
  almost everywhere measurability and a finite second moment
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:154`).
  `lpMeas` has carrier precisely the classes possessing a
  `𝒢`-strongly-measurable representative
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/AEMeasurable.lean:88`).
  For finite-dimensional Euclidean targets this is ordinary
  `𝒢`-measurability. `starProjection` is the inclusion of the orthogonal
  projection onto that submodule
  (`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean:131`).
- **Carriers/types: PASS.** The admissible functions in the first two
  targets are genuinely measurable functions in `L²`; the third passes to
  their classes in the complete real Hilbert space `L²(P;R^n)`. No
  completeness or vector-space hypothesis is missing. Mathlib derives the
  complete subspace from `h𝒢`; it is not assumed as an unexplained premise.
- **Independence of representatives: PASS.** `MemLp.toLp_congr` identifies
  almost everywhere equal inputs, and `MemLp.coeFn_toLp` returns them up
  to almost everywhere equality
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean:115`).
  Conditional expectation is invariant under the same relation
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean:201`).
  Every mean squared error is invariant under almost everywhere equality,
  and both identities are almost sure, so no value at an exceptional point
  enters the result.
- **Characterization: PASS.** `lpMeas` is the whole admissible class after
  quotienting, not a smaller class such as the linear span of observations.
  The first target establishes actual admissibility and optimality, and the
  second proves uniqueness. Conditional expectation is characterized by
  its sub-σ-algebra measurability and integrals over measurable events;
  its equality to the projection is supported directly by
  `MemLp.condExpL2_ae_eq_condExp` in
  `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean:399`.
- **Arbitrary choices: PASS.** A chosen conditional-expectation
  representative is strongly measurable, and only its equivalence class
  and integrals occur in the conclusions. Projection is uniquely
  determined. Classical representative choices therefore cannot change
  the mathematical claim.

## Vacuity, junk values, constants, and known traps

The hypotheses are satisfiable and are not an encoded assumption of the
conclusion. On a two-point fair probability space with trivial `𝒢`, take
`n=1` and `X` equal to 0 and 2. Conditional expectation is the constant 1
with loss 1; the admissible constant 0 has loss 2. Thus optimality has
nontrivial content. Full information `𝒢=F` gives loss zero and almost sure
uniqueness. Constants, including zero, give examples for every dimension.

All explicit Bochner integrals are of integrable functions: `X-Y` and
`X-Xhat` belong to `L²` whenever the corresponding hypotheses hold, and
`P[X|𝒢]` belongs to `L²` by the projection characterization. Hence their
squared norms belong to `L¹`. An unmeasurable or infinite-loss competitor
cannot produce a junk zero because it must satisfy both admissibility
premises. Separately, `condExp` has zero fallback branches for failure of
σ-algebra inclusion, σ-finiteness of the trimmed measure, or input
integrability. These are all excluded by `h𝒢`, the probability assumption,
and `L² ⊆ L¹`; see
`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean:101`.
There is no differentiation or division in the claims.

There are no existential constants. The unique estimator class depends
only on the state `X`, information `𝒢`, and law `P`; it cannot depend on the
competitor `Y`. This matches the source. The targets assert the full best
estimate, including existence, uniqueness, and projection, rather than a
weak intermediate result. All hypotheses have standard probability and
Hilbert-space readings. Exponent 2 is the least-squares problem itself,
not a missing `p=∞` endpoint.

The vector-valued trap is addressed by the explicit real Euclidean Hilbert
target. No compact-support/subdomain, `(L∞)*=L¹`, or `L¹` weak-compactness
claim appears. No source misprint affecting these statements was found.

## Mechanical checks and limits

The read-only `mfg.py coherence` run reported `coherence: 1839 notes,
0 problems`, with no `warning:` lines. The informational count of 441
upstream declarations without notes is project-wide. Direct inspection
also found no project-defined argument-free `Prop`, structure field hiding
an extra premise, or bundled assumption of best-estimate existence. The
challenge imports only Mathlib; its statement closure has no local
predicate bundle.

`mfg.py audit-form` was run on this comparison and accepted its verdict and
binder tables. No proof build, audit recording, approval, or git write was
performed.
