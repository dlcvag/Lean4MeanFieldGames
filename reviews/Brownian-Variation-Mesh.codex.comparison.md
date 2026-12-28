# Fidelity comparison (codex, 19 December 2026)

## Source reconstruction and reading order

Source: `literature/books/foundations/Oksendal2003.pdf`, bibliography key
`MR2001996`, sixth edition. Printed page numbers are used below.
Process disclosure: the initial metadata read inadvertently included the notes'
statements and embedded Lean signatures. Thus the requested blind source-first
reading order was not achieved. The reconstruction below was written from the
source PDF before opening any challenge or implementation file, but cannot be
represented as independent of that initial exposure. No other auditor's
comparison was consulted.

Standing conventions: a probability space (Omega,F,P), nonnegative deterministic
time, real Euclidean state spaces, Brownian Gaussian independent increments and
adaptation to the history filtration (pp. 10–15, 25, 34). Brownian paths use a
continuous version (p. 15). The stochastic integral uses a continuous version
(p. 33; its W extension on p. 35). Definition 3.3.2 requires jointly measurable,
adapted integrands with pathwise finite squared time integral almost surely;
Definition 4.1.1 additionally requires adapted drift with pathwise locally finite
absolute time integral. The source does not explicitly require joint
measurability of the drift. All times/horizons are universally quantified;
constants introduced as bounds are fixed independently of partition refinement.

Printed pp. 46–48, proof of Theorem 4.1.2: for every fixed t, partitions of
[0,t] refine the elementary u,v cells and their maximum length tends to zero.
Bounded adapted weights in the squared-increment term are g_xx(t_j,X_tj)v_j^2;
those in the cross term are g_xx(t_j,X_tj)u_jv_j. The source computes respectively
2 sum E[a_j^2] Delta t_j^2 and sum E[a_j^2] Delta t_j^3 as second moments.
Both vanish under a uniform bound. The squared-increment conclusion at (4.1.13)
also identifies the limit with a time integral; the error estimate alone does
not supply the Riemann-sum limit. Partitions are deterministic, with arbitrary
finite cardinality, endpoints 0,t, and nonnegative lengths.


## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/BrownianVariationMesh.lean:31` and `:48`
match the two limits in the note, including the product ordering, real-valued
time differences, and exponent 2 in `eLpNorm`. The mesh is a supremum in NNReal;
monotonicity makes truncated subtraction the ordinary nonnegative cell length.
There is no uniform-grid, nested-partition, or deterministic rate assumption.
The endpoints telescope to t. The note expressly leaves the time-integral
identification to Brownian-Variation-Integral, so these are the two advertised
moment estimates rather than a replacement for the full Ito formula.

The source's Exercise 2.17(a), printed pp. 19–20, also checks the a=1 case.
Its terminal-index misprint is already recorded in
`paper_registry/misprints/Oksendal2003.md`, currently row 2. The note's reference
to row 1 is stale; the mathematical reading, sums over cells, is nevertheless
unambiguous and correct. This is a nonblocking citation correction, not a new
source misprint or a change to the statement.

## Binder table (identical for each of the two targets)

Each row applies separately to both targets; no target adds another hypothesis.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| `Ω : Type*` | typing | Sample space; the universe level has no mathematical effect. |
| `mΩ : MeasurableSpace Ω` | standing | Ambient sigma algebra F. |
| `B` | source | The driving Brownian process, real or Euclidean as specified. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | Increasing sub-sigma-algebras of F; the history filtration or its admissible enlargement. |
| `P : Measure Ω` | standing | Probability follows from the Brownian law assumptions, not an unrestricted infinite measure. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | ruled (plan.md section 14) | Dropping path continuity for these moment estimates is justified by the proof below. |
| `hB.toIsPreBrownianReal` | standing | Zero-start real Brownian finite-dimensional laws. |
| `hB.hasLaw`, every finite set of times | standing | Gaussian laws; includes a.e. measurability and equality of pushforward measures. Total mass is one. |
| `hB.adapted`, every time | standing | B_t is ℱ_t-measurable. |
| `hB.indep_sub`, every s ≤ t | standing | The increment is independent of the whole past sigma algebra, not just of one random variable. |
| `t : ℝ≥0` | source | Arbitrary fixed finite horizon, including zero. |
| `τ : ℕ → ℕ → ℝ≥0` | typing | Sequence of deterministic partitions; constant extension after the last endpoint. |
| `K : ℕ → ℕ` | typing | Finite cell count for each partition, with no assumed rate of growth. |
| `hτ : ∀ N, Monotone (τ N)` | source | Ordered endpoints; repetitions give zero-length cells. |
| `hτ0 : ∀ N, τ N 0 = 0` | source | Left endpoint. |
| `hτK : ∀ N, τ N (K N) = t` | source | Right endpoint. |
| `hmesh` | source | The maximum cell length tends to zero as N tends to infinity. |
| `a : ℕ → ℕ → Ω → ℝ` | ruled (plan.md section 14) | Arbitrary bounded adapted weights, possibly depending on refinement; the source calculation uses only these properties. |
| `ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)` | standing | Left endpoint measurability; unused indices may be filled with zero. |
| `M : ℝ` | typing | A deterministic common bound, fixed before refinement. |
| `hab : ∀ N j ω, abs (a N j ω) ≤ M` | ruled (plan.md section 7, restricted statements) | The explicitly bounded case; this is stronger than elementary alone in source (3.1.9). |
| `N` in `atTop`, `j` in `range (K N)`, `ω` | typing | Refinement index, cell index, and sample point; all quantifier scopes are explicit in the bounds and sums. |


## Independent proof sketch and dependence

Let δ_N be the mesh. The squared-increment centered sum has second moment
2 sum_j E[a_Nj²](Delta τ_j)² <= 2 M² δ_N t. For the mixed time/Brownian
sum, the centered increments themselves are independent of their past, and the
same off-diagonal cancellation gives second moment
sum_j E[a_Nj²](Delta τ_j)³ <= M² δ_N² t. Taking square roots proves both L2
limits. These calculations validate the section 14 generalization to arbitrary
bounded adapted refinement-dependent weights and Brownian motions without path
continuity. The estimates use only M,t,δ_N; there are no existential constants or
witnesses with hidden dependence on the partition or ω.

At t=0 all terms vanish. K_N=0 forces t=0 by the endpoint hypotheses, and the
NNReal empty supremum is zero, the correct empty mesh in that degenerate case.
Repeated times contribute zero. Past the last cell, extend the endpoints by t
and the weights by zero; universal hypotheses at unused indices add no actual
restriction. Ordinary uniform grids with K_N=N+1 give nonempty examples at t>0.

## Definitions, vacuity, and common analytic checks

`IsFilteredPreBrownianReal` in
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34` has exactly the
parent finite-dimensional law, adaptation, and independent-increment fields in
the table. Body: sound. Carrier: real processes on nonnegative time, appropriate.
Representative independence: finite-dimensional laws and the displayed finite
sums are invariant under a.e. changes at each of their finitely/countably many
sample times, provided the chosen processes still satisfy adaptation.
Characterization: this is Brownian motion for the filtration without a path
continuity requirement, not merely a collection of moment constraints. Choice:
none. Mathlib's inherited `IsPreBrownianReal.hasLaw` forces P(Omega)=1, so a zero
measure does not provide a false witness. No completeness or right continuity of
the filtration is used: conditioning independent increments and finite sums work
on arbitrary sub-sigma-algebras. This is the general measure-theoretic setting
allowed by plan.md section 14 and serves the Ito proof.

Every bounded coefficient is measurable and in every finite Lp(P). Each Gaussian
increment has every finite moment. Products in the second-moment calculation are
integrable by the fourth-moment bound and Cauchy–Schwarz. Thus the Bochner
integrals are genuine expectations and `eLpNorm` is the finite L2 norm, rather
than an extended-norm artifact. No differentiability or division-by-zero issue
occurs in these finite sums. Natural-filtration Wiener motion with deterministic
weights 0 or 1 witnesses consistency; zero weights are not the only examples.
Repeated endpoints are harmless. Negative bounds have no witnesses on a
probability space and do not make the entire theorem vacuous.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific
warning and no argument-free Prop warning for this note. Its two failures were
that the built book edition and built status edition are out of date; it also
reported 430 upstream declarations without notes across the repository. These
are not concealed passing checks, and no generated file was rewritten. The
project definitions reached here were inspected as text; none adds an unnamed
fixed proposition as a hypothesis.

The configured solution module is absent in this checkout. The named target(s)
are currently `sorry` declarations in the independent challenge. This is a
statement-fidelity assessment, not certification of an implemented proof,
challenge comparison, or kernel replay. The known compact-support, L-infinity
duality, and L1 weak-compactness traps are inapplicable. Real scalars and the
specified finite-dimensional Euclidean spaces have the completeness and
measurability needed here; no unstated vector-target generalization is used.

Validation: `mfg.py audit-form` was run on this comparison with the other five.
Only the six requested comparison files were written in the repository.

Verdict: PASS
Both mesh limits faithfully state the advertised part of the proof. The stale
misprint-row number is cosmetic. The reading-order limitation is disclosed above.
