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

Printed pp. 46–48, proof of Theorem 4.1.2: X is the continuous Ito process,
g is C2 on [0,infinity) x R, and the proof first reduces to bounded g and relevant
partial derivatives and to elementary u,v. For every fixed horizon t and
partitions refining the elementary cells, a(s)=g_xx(s,X_s)v_s^2 satisfies
sum a(t_j)(Delta B_j)^2 -> integral_0^t a(s) ds in L2(P) as mesh tends to zero.
The approximation coefficients are adapted; uniform boundedness controls the
second moments. Continuity of s -> g_xx(s,X_s) and cell constancy of v justify
the Riemann limit. Neither the finite quadratic-variation calculation nor this
Riemann argument uses any further relation between X and its drift. This is a
claim inside the reduced proof, not a statement for arbitrary measurable v.


## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/BrownianVariationIntegral.lean:42` matches the
note's integral limit, not merely a centered-sum estimate. The integrand is
`deriv (deriv (g s)) (X s ω) * v s ω ^ 2`; the same weight is used in each sum.
The endpoints, finite sum range, exponent 2, and mesh topology agree. The
assumption `hvτ` is equality of processes at every time in each half-open cell,
not just equality at endpoints or for almost every sampled time.

This is the bounded, elementary-coefficient stage of the proof on pp. 46–48.
The bound on v is an explicit restriction: p. 26 defines elementary processes in
V without bounding them. The note states its bound and identifies the bounded
library elementary class; plan.md section 7 permits that disclosed scope. The
hypothesis that v is constant on every cell expresses partitions refining its
jump times. No extra jump-time condition has been slipped into an assertion
about arbitrary measurable diffusion. Allowing any continuous adapted X and only
bounding g_xx, rather than assuming the whole Ito equation and bounds on every
first derivative, is a genuine generalization, verified below under section 14.

## Binder table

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
| `g : ℝ → ℝ → ℝ` | typing | An extension to negative time, where no values or derivatives are used. |
| `hg : ContDiffOn ℝ 2 ... (Ici 0 ×ˢ univ)` | source | C2 regularity on the closed half-plane. |
| `C : ℝ` | typing | One deterministic bound for the spatial second derivative. |
| `hgC : ∀ s x, 0 ≤ s → abs (deriv (deriv (g s)) x) ≤ C` | source | The bounded-derivative reduction in the proof. |
| `X : ℝ≥0 → Ω → ℝ` | ruled (plan.md section 14) | Any process with the next three regularity properties; its drift is irrelevant to this claim. |
| `v : ℝ≥0 → Ω → ℝ` | source | The elementary diffusion coefficient in the reduced proof. |
| `hXm : Measurable (Function.uncurry X)` | ruled (docs/STOCHASTIC_PLAN.md, ST4, decision of 17 December 2026) | Joint measurability for the Ito-formula setting. |
| `hXa : Adapted ℱ X` | ruled (docs/STOCHASTIC_PLAN.md, ST4, decision of 17 December 2026) | Adaptation in the Ito-formula setting. |
| `hXc : ∀ᵐ ω, Continuous (X · ω)` | ruled (docs/STOCHASTIC_PLAN.md, ST4, decision of 17 December 2026) | Continuous-path version in the Ito-formula setting. |
| `hvm : Measurable (Function.uncurry v)` | source | Condition (i), Definition 3.1.4, retained in W and elementary processes. |
| `hva : Adapted ℱ v` | source | Condition (ii), left-adapted elementary diffusion. |
| `M : ℝ` | typing | Deterministic bound for v, fixed independently of refinement. |
| `hvM : ∀ s ω, abs (v s ω) ≤ M` | ruled (plan.md section 7, restricted statements) | The note explicitly assumes bounded v, a bounded elementary reduction. |
| `hvτ : ∀ N j<K N, ∀ s∈Ico (τ N j) (τ N (j+1)), v s = v (τ N j)` | source | The Taylor increment identity (4.1.12) uses partitions refining elementary cells. |
| `N`, `j`, `s`, `x`, `ω` in the hypotheses/conclusion | typing | Respectively refinement, cell, nonnegative time (or real time constrained ≥0), spatial point, sample point; bounds are universal. |


## Independent proof sketch, constants, and junk values

Set F(s,ω)=g_xx(s,X_s(ω)). The centered quadratic-variation error has second
moment at most 2 C² M⁴ t δ_N. On every continuous path of X, F is uniformly
continuous on [0,t]. Cell constancy of v makes the remaining Riemann error
bounded by M² t times the modulus of continuity of F at δ_N, hence it tends to
zero pathwise. Its absolute value is at most 2 C M² t. Dominated convergence on
the probability space gives L2 convergence. This proves the generalized setting
without using an Ito decomposition of X or continuity of B. Constants in these
estimates depend on C,M,t (and the pathwise modulus only in the intermediate
pointwise estimate), never on N; the final conclusion is a limit with no
existential constant or choice of subsequence.

For each s>=0 the entire spatial line lies in the C2 domain. Restricting hg to
that line gives a genuinely twice differentiable function x -> g(s,x); the
nested `deriv` is therefore the classical derivative, even at s=0. Negative-time
extension choices are irrelevant. Its dependence on (s,x) on the half-plane is
continuous. Joint measurability of X and v makes the time integrand measurable
for every ω, and its bound C M² on a finite interval makes it integrable for every
ω, even the exceptional discontinuous paths. Thus the Bochner time integral is
not a nonintegrability fallback. Exceptional paths are only discarded in the
convergence argument. The resulting random variable is measurable by parameter
integration. Gaussian fourth moments and bounded weights ensure that every
random sum lies in L2(P).

`timeVolume` at `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:65` is the
restriction to Icc(0,t) of Lebesgue measure pulled back through NNReal inclusion.
Body: correct, because the inclusion is measurable and injective with measurable
image. Carrier: nonnegative real time, matching the source. Representative
independence: ordinary Lebesgue a.e. invariance. Characterization: actual
Lebesgue time integration, with no probability normalization. Choice: none.
Endpoint inclusion versus half-open cells changes a finite null set only.

For a nonzero example take Wiener B, X=B, g(s,x)=x²/2, v=1, and uniform grids
with K_N=N+1. The conclusion becomes the quadratic variation tending to t.
The assumptions also allow v=0, but that is not their sole realization. At t=0
both sides vanish. Constant extension of τ beyond K_N is harmless.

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
The target identifies the integral limit under its explicitly stated bounded
cellwise setting, with no junk derivative or integral. The reading-order
limitation is disclosed above.
