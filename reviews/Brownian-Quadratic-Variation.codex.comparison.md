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

Printed pp. 46–48, proof of Theorem 4.1.2: fix a horizon t, an Ito process X,
a C2 function g, and elementary drift u and diffusion v after reduction to
bounded derivatives. For deterministic partitions refining the elementary cells,
write a_j = g_xx(t_j,X_tj) v(t_j)^2, Delta B_j = B_t(j+1)-B_tj. The displayed
second-moment computation equals twice the sum of E[a_j^2] Delta t_j^2.
The past measurability of a_j is essential; the bound on E[a_j^2] must be uniform
in j and refinement. The printed limit is along mesh tending to zero and is the
integral of a, not just the error relative to a Riemann sum. Its Riemann-sum
identification also uses continuity of g_xx(t,X_t) and the elementary v cells.
The finite identity does not require uniform partitions or path continuity of B.


## Source against note; note against Lean

The note's two-item Statement matches
`Challenges/AnalysisBase/Stochastic/BrownianQuadraticVariation.lean:33` and
`:46`: the first is the exact moment identity, the second is convergence of the
centered sums on uniform partitions. The coefficient 2, both squares, the
finite range j<N, and the placement of expectation agree. In particular `ham`
is measurability for ℱ at the left endpoint; the generated note listing suppresses
that implicit measurable-space argument, but the challenge does not.

The Fidelity section expressly discloses the uniform-partition restriction and
the absence of the Riemann-limit identification, pointing to the two companion
notes. This is a permitted stepping stone under plan.md section 7, not a claim
to have established all of (4.1.13) in this note. Arbitrary adapted bounded a_j
and pre-Brownian rather than continuous B are valid generalizations under
section 14; the independent calculation below verifies them.

The book's definition of elementary on p. 26 does not itself impose boundedness.
Its isometry is first stated for bounded elementary functions. Consequently the
note's explicit bound should be read as the disclosed bounded reduction, not as
a claim that every elementary process of the source is bounded.

## Binder table: finite identity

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
| `τ : ℕ → ℝ≥0` | ruled (plan.md section 14) | Any deterministic sequence of times, not necessarily starting at zero; increments alone enter. |
| `hτ : Monotone τ` | source | The times are ordered. |
| `a : ℕ → Ω → ℝ` | ruled (plan.md section 14) | Any bounded left-adapted weights, not necessarily samples of g_xx v². |
| `ham : ∀ j, Measurable[ℱ (τ j)] (a j)` | standing | Measurability with respect to the past at the left endpoint. |
| `M : ℝ` | typing | Names the uniform bound. |
| `hab : ∀ j ω, abs (a j ω) ≤ M` | ruled (plan.md section 7, restricted statements) | Explicitly bounded coefficients; the note claims this case. |
| `N : ℕ` | source | Every finite number of cells; N=0 is the empty identity. |


## Binder table: uniform limit

Every common binder and Brownian field occurs again in the second target.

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
| `t : ℝ≥0` | source | Fixed finite horizon. |
| `a : ℕ → ℕ → Ω → ℝ` | ruled (plan.md section 14) | Refinement-dependent weights are permitted by the same uniform estimate. |
| `ham : ∀ N j, Measurable[ℱ (j*t/N)] (a N j)` | standing | Left-endpoint adaptedness, with unused coefficients filled by zero. |
| `M : ℝ` | typing | One deterministic bound for all refinements. |
| `hab : ∀ N j ω, abs (a N j ω) ≤ M` | ruled (plan.md section 7, restricted statements) | Explicitly bounded case, independently of N. |
| `N` in the limiting sequence; `j` in the sums | typing | Uniform grids, an explicit restriction permitted by plan.md section 7; both indices are natural numbers. |
| `ω` in the integrals and bounds | typing | Sample point, universally quantified in the bound and integrated in the conclusion. |


## Independent proof sketch and dependence

Put Z_j=(Delta B_j)^2-Delta τ_j. Independence from ℱ_(τ_j) gives
E[Z_j]=0 and E[Z_j²]=2(Delta τ_j)². For i<j, a_i Z_i a_j is
ℱ_(τ_j)-measurable and integrable, so its product with Z_j has zero mean.
The diagonal term is E[a_j²] E[Z_j²]. This proves the exact identity without
continuity of B and for any start time τ_0. On a uniform grid its right-hand
side is at most 2 M² t²/N, tending to zero. This also proves the generalization
to a depending on N. The bound depends only on M,t,N, not on the realization,
weights, filtration, or choice of Brownian probability space. No existential
constant or witness is concealed in the conclusion.

For N=0, Lean's t/0=0 selects grid time zero, but both sums are empty; convergence
ignores that single index. For j>=N no coefficient is used. Setting those
coefficients to zero preserves all relevant sums and hypotheses. At t=0 every
increment vanishes. Arbitrary partitions with prescribed endpoints extend
monotonically past their last point, so the infinite sequence encoding loses no
finite partition.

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
The two stated mathematical contracts match the explicitly declared scope and
the source calculation, with the initial reading-order limitation disclosed above.
